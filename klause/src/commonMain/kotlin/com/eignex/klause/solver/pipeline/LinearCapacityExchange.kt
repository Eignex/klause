package com.eignex.klause.solver.pipeline

import com.eignex.klause.backtrack.LP_WORK_PER_NODE
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.lp.SourceLpBudget
import com.eignex.klause.lp.optimization.LinearAuthority
import com.eignex.klause.lp.optimization.LinearAuthorityResult
import com.eignex.klause.lp.optimization.LinearCapacitySupports
import com.eignex.klause.lp.optimization.LinearPinnedObjective
import com.eignex.klause.lp.optimization.atScope
import com.eignex.klause.lp.optimization.linearCoordinatesSupported
import com.eignex.klause.lp.optimization.numericCoordinates
import com.eignex.klause.lp.optimization.withLinearAuthority
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.evidence.SourceClaim
import com.eignex.klause.solver.evidence.SourceCoordinate
import com.eignex.klause.solver.evidence.SourceDerivation
import com.eignex.klause.solver.evidence.SourceEvidence
import com.eignex.klause.solver.evidence.SourceEvidenceCheck
import com.eignex.klause.solver.evidence.SourceEvidenceVerifier
import com.eignex.klause.solver.evidence.SourceInequality
import com.eignex.klause.solver.evidence.SourcePremise
import com.eignex.klause.solver.evidence.SourceProofContext
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.times

internal class LinearCapacityExchange private constructor(
    private val source: SourceProofContext,
    private val centers: BooleanArray,
    private val cutoff: BigFraction,
    private val aspiration: BigFraction,
    private val budget: SourceLpBudget,
    private val originalCheck: (Sample, BigFraction, ExecutionControl) -> Boolean,
    private val groupSettings: TheoryParams?,
    paidRootRanking: SourceEvidence?,
) : AutoCloseable {
    private class Pose(val root: Int?, val changes: Set<Int>)
    private class Local(val changes: Set<Int>, val value: BigFraction)
    private class Probe(val pose: Pose, val query: SourceProofContext)
    private class Group(val closed: Set<Int>, val released: Set<Int>)
    private class GroupProbe(
        val query: SourceProofContext,
        val state: OpenTheorySolveState,
        val search: LinearAuthorityInvocation,
    ) {
        var turns = 0
        var terminal = false
        var witness: Sample? = null
    }

    private val funding = checkNotNull(budget.funding)
    private val startWork = funding.spent
    private val startBytes = funding.allocated
    private val binary = source.numericCoordinates().filter { it.kind == SourceCoordinate.Kind.Integer }
    private val radiusRow = SourceInequality(binary.associateWith {
        if (centers[it.id]) BigFraction.MINUS_ONE else BigFraction.ONE
    }, BigFraction.ofLong(RADIUS.toLong() - centers.count { it }))
    private val base = privateContext("base", source.premises + ("proximity-radius" to SourcePremise(radiusRow)))
    private val target = privateContext("target", base.premises + ("proximity-target" to SourcePremise(
        SourceInequality(source.objective, aspiration - source.objectiveConstant))))
    private val authority = LinearAuthority(budget, retainLp = true)
    private var activeStop = ExecutionControl.Never
    private val proofStop = ExecutionControl { activeStop() }
    private val localRefutations = refutations(base)
    private val combinedRefutations = refutations(target)
    private var supports: LinearCapacitySupports? = null
    private val local = linkedMapOf<Int, Local>()
    private val pending = ArrayDeque<Pose>()
    private val seen = hashSetOf<Set<Int>>()
    private var opening = emptyList<Int>()
    private var active: Probe? = null
    private val groups = ArrayDeque<Group>()
    private var group: GroupProbe? = null
    private var paidRanking = paidRootRanking
    private var started = false
    private var composing = false
    var finished: Boolean = false
        private set
    var consultations: Int = 0
        private set
    var refutationHits: Int = 0
        private set
    var unsupportedCenter: Boolean = false
        private set
    var usedPaidRootRanking: Boolean = false
        private set

    fun advance(cancellation: ExecutionControl): Sample? {
        if (finished) return null
        val checking = object : ExecutionControl() {
            private val meter = WorkMeter { units -> budget.observe(boundCertification = units) }
            override fun isCancelled(): Boolean = cancellation() || funding.paused || exhausted()
            override fun deadline() = cancellation.deadline()
            override val accounting: WorkMeter get() = meter
        }
        activeStop = checking
        return try {
            if (prepareSupports(checking)) advanceChecked(checking) else {
                if (exhausted()) close()
                null
            }
        } finally {
            activeStop = ExecutionControl.Never
        }
    }

    private fun prepareSupports(stop: ExecutionControl): Boolean {
        if (supports != null) return true
        if (stop() || !charge(64L * centers.size, 32L * centers.size, stop)) return false
        val candidate = LinearCapacitySupports(base, centers, proofStop) { work, bytes ->
            charge(work, bytes, proofStop)
        }
        if (stop()) return false
        if (!candidate.captured || !candidate.canExchange()) {
            unsupportedCenter = candidate.captured
            close()
            return false
        }
        supports = candidate
        return true
    }

    private fun advanceChecked(checking: ExecutionControl): Sample? {
        while (!checking()) {
            if (!started && groupSettings != null) {
                val paid = paidRanking
                paidRanking = null
                if (paid != null) {
                    enlist(paid, source, checking)
                    if (groups.isNotEmpty() && !checking()) {
                        started = true
                        usedPaidRootRanking = true
                    } else groups.clear()
                }
            }
            if (groupSettings != null && started && active == null) return advanceGroups(checking)
            val probe = active ?: next(checking)?.also { active = it } ?: break
            val before = funding.spent
            val result = consult(probe, checking)
            if (checking()) break
            if (result.paused && funding.spent > before) continue
            if (result.paused) break
            active = null
            consultations++
            val sample = result.incumbent
            if (sample != null) {
                val value = source.linearValue(sample, checking)
                if (groupSettings == null && value != null && admissible(probe.query, sample, value, checking)) {
                    close()
                    return sample.also { it.capacityExchangeWitness = true }
                }
                val root = probe.pose.root
                if (root != null && value != null && local[root]?.let { it.value <= value } != true &&
                    originalCheck(sample, value, checking) && !checking()
                ) {
                    local[root] = Local(probe.pose.changes, value)
                }
            }
            if (probe.pose.changes.isEmpty()) enlist(result.bound, probe.query, checking)
        }
        if (exhausted()) close()
        return null
    }

    private fun refutations(context: SourceProofContext): LinearRefutationReuse =
        LinearRefutationReuse(context, budget, proofStop, maximumEntries = 8, maximumBytes = 262_144,
            maximumAllocation = 8_388_608)

    private fun consult(probe: Probe, checking: ExecutionControl): LinearAuthorityResult {
        val cache = if (probe.query.scope.revision == base.scope.revision) localRefutations else combinedRefutations
        cache.find(probe.query.scope.condition, consume = true)?.let { proof ->
            refutationHits++
            return LinearAuthorityResult(evidence = proof)
        }
        val result = authority.advance(probe.query, checking, cuts = false)
        val proof = result.evidence
        if (proof?.claim == SourceClaim.Refutation && !checking()) cache.retain(proof)
        return result
    }

    private fun advanceGroups(checking: ExecutionControl): Sample? {
        while (!checking()) {
            val trial = group ?: openGroup(checking)?.also { group = it } ?: break
            val witness = trial.witness
            if (witness != null) {
                val value = source.linearValue(witness, checking)
                val accepted = value != null && admissible(trial.query, witness, value, checking)
                if (checking()) break
                if (accepted) {
                    close()
                    return witness.also { it.capacityExchangeWitness = true }
                }
                trial.witness = null
            }
            if (trial.terminal || trial.turns == GROUP_TURNS) {
                group = null
                trial.search.close()
                continue
            }
            val before = trial.state.work.spent
            val result = trial.search.runSlice(ExecutionControl.Never, GROUP_SLICE_MS, GROUP_SLICE_WORK) { point, _ ->
                trial.witness = point
            }
            trial.terminal = result != null
            budget.observe(preparation = (trial.state.work.spent - before) * LP_WORK_PER_NODE)
            trial.turns++
            consultations++
        }
        if (exhausted() || (group == null && groups.isEmpty())) close()
        return null
    }

    private fun openGroup(checking: ExecutionControl): GroupProbe? {
        val shape = groups.firstOrNull() ?: return null
        val settings = checkNotNull(groupSettings)
        val query = scoped(target, Pose(null, shape.closed), checking, shape.released)?.query ?: return null
        if (checking()) return null
        val params = settings.copy(sourceIncumbentCompletion = false, sourceRefutationCenterStep = false)
        val state = OpenTheorySolveState(params)
        val invocation = LinearAuthorityInvocation(query, params, state = state, borrowedAuthority = authority,
            boundOrdered = true, guidance = true, funding = funding, cuts = false, supportBranching = false,
            useSourceGap = false, useExistingGrant = true, containingPause = { proofStop() })
        groups.removeFirst()
        return GroupProbe(query, state, invocation)
    }

    private fun admissible(
        query: SourceProofContext, sample: Sample, value: BigFraction, stop: ExecutionControl,
    ): Boolean {
        if (value >= cutoff || value > aspiration) return false
        val scope = target.scope.copy(condition = query.scope.condition)
        val receiving = target.atScope(scope).withLinearAuthority()
        val evidence = SourceEvidence(scope, SourceClaim.Witness(sample), SourceDerivation.SourceWitness)
        return SourceEvidenceVerifier(receiving).verify(evidence, stop) == SourceEvidenceCheck.Checked &&
            originalCheck(sample, value, stop) && !stop()
    }

    private fun next(stop: ExecutionControl): Probe? {
        if (!started) {
            val pose = Pose(null, emptySet())
            return scoped(base, pose, stop)?.also {
                started = true
                seen += pose.changes
            }
        }
        while (!stop()) {
            val pose = pending.firstOrNull()
            if (pose != null) {
                val query = scoped(if (pose.root == null) target else base, pose, stop) ?: return null
                pending.removeFirst()
                return query
            }
            if (composing || local.size < 2) {
                close()
                return null
            }
            composing = true
            compose()
        }
        return null
    }

    private fun scoped(context: SourceProofContext, pose: Pose, stop: ExecutionControl,
        released: Set<Int> = emptySet()): Probe? {
        if (!charge(32L * (binary.size + 1), 128L * (binary.size + 1), stop)) return null
        val inherited = context.scope.condition
        val lower = inherited.lower.toMutableMap()
        val upper = inherited.upper.toMutableMap()
        for (coordinate in binary) {
            if (coordinate.id in released) continue
            val flipped = coordinate.id in pose.changes
            val value = if (centers[coordinate.id] != flipped) BigFraction.ONE else BigFraction.ZERO
            lower[coordinate] = maxOfFraction(value, lower[coordinate])
            upper[coordinate] = minOfFraction(value, upper[coordinate])
        }
        val condition = inherited.copy(lower = lower, upper = upper)
        return Probe(pose, context.atScope(context.scope.copy(condition = condition)))
    }

    private fun enlist(bound: SourceEvidence?, query: SourceProofContext, stop: ExecutionControl) {
        val scores = scores(bound, query, stop) ?: return
        val supports = requireNotNull(this.supports)
        val fixed = supports.fixedActivators()
        val roots = scores.entries.filter { (id, value) ->
            centers[id] && id !in fixed && value > BigFraction.ZERO
        }.sortedWith { left, right -> right.value.compareTo(left.value) }.take(ROOTS)
        opening = scores.entries.filter { (id, value) ->
            !centers[id] && id !in fixed && value < BigFraction.ZERO
        }.sortedWith { left, right -> left.value.compareTo(right.value) }.take(ROOTS).map { it.key }
        if (groupSettings != null) {
            enlistGroups(roots.map { it.key }, supports)
            return
        }
        for ((root, _) in roots) {
            val near = supports.nearbyOpenings(root)
            val options = (0 until (1 shl near.size)).sortedByDescending { it.countOneBits() }.take(LOCAL_POSES)
            for (option in options) {
                val changes = near.filterIndexed { index, _ -> option and (1 shl index) != 0 }.toSet() + root
                if (seen.add(changes)) pending += Pose(root, changes)
            }
        }
    }

    private fun enlistGroups(roots: List<Int>, supports: LinearCapacitySupports) {
        val nearby = roots.associateWith(supports::nearbyOpenings)
        for ((index, first) in roots.withIndex()) {
            for (second in roots.drop(index + 1)) {
                val released = (nearby.getValue(first) + nearby.getValue(second) + opening).toSet()
                if (released.size >= 2) groups += Group(setOf(first, second), released)
            }
        }
    }

    private fun scores(
        bound: SourceEvidence?, query: SourceProofContext, stop: ExecutionControl,
    ): Map<Int, BigFraction>? {
        if (bound?.scope != query.scope || bound.claim !is SourceClaim.Bound) return null
        val dual = (bound.derivation as? LinearPinnedObjective)?.bound as? SourceDerivation.Combination ?: return null
        val values = linkedMapOf<Int, BigFraction>()
        for ((id, value) in source.objective) if (id.kind == SourceCoordinate.Kind.Integer) values[id.id] = value
        for ((weight, reason) in dual.terms) {
            if (reason is SourceDerivation.Assumption) continue
            val premise = (reason as? SourceDerivation.Premise)?.id?.let(query::premise) ?: return null
            val row = premise.inequality
            if (!charge(16L * (1L + row.supportSize), 64L * (1L + row.supportSize), stop)) return null
            for ((id, value) in row.coefficients) {
                if (id.kind == SourceCoordinate.Kind.Integer) {
                    values[id.id] = (values[id.id] ?: BigFraction.ZERO) + weight * value
                }
            }
        }
        return values
    }

    private fun compose() {
        val localMoves = local.values.toList()
        val combinations = localMoves.flatMapIndexed { index, first ->
            localMoves.drop(index + 1).map { second ->
                Local(first.changes + second.changes, first.value + second.value)
            }
        }.sortedWith { left, right -> left.value.compareTo(right.value) }
        for (added in listOf(emptySet<Int>()) + opening.map { setOf(it) }) {
            for (combined in combinations) {
                val exchanged = combined.changes + added
                if (exchanged.size <= RADIUS && seen.add(exchanged)) pending += Pose(null, exchanged)
            }
        }
    }

    private fun privateContext(tag: String, premises: Map<String, SourcePremise>): SourceProofContext =
        SourceProofContext(source.scope.copy(revision = source.scope.revision.copy(
            identity = "${source.scope.revision.identity}/capacity-exchange/$tag")),
            source.coordinates, premises, source.objective, source.objectiveConstant, source.semanticsChecker,
            source.semantics)

    private fun maxOfFraction(left: BigFraction, right: BigFraction?): BigFraction =
        if (right != null && right > left) right else left

    private fun minOfFraction(left: BigFraction, right: BigFraction?): BigFraction =
        if (right != null && right < left) right else left

    private fun exhausted(): Boolean = funding.exhausted || funding.spent - startWork >= WORK ||
        funding.allocated - startBytes >= BYTES || consultations >= CONSULTATIONS || budget.operationDenied

    private fun charge(work: Long, bytes: Long, stop: ExecutionControl): Boolean {
        if (stop() || work >= minOf(funding.availableWork, WORK - (funding.spent - startWork)) ||
            bytes >= minOf(funding.remainingAllocation, BYTES - (funding.allocated - startBytes))) return false
        budget.observe(preparation = work)
        funding.charge(0L, bytes)
        return !stop()
    }

    override fun close() {
        if (finished) return
        finished = true
        pending.clear()
        groups.clear()
        active = null
        supports = null
        try {
            group?.search?.close()
        } finally {
            group = null
            try {
                authority.close()
            } finally {
                localRefutations.clear()
                combinedRefutations.clear()
            }
        }
    }

    companion object {
        private const val ROOTS = 3
        private const val LOCAL_POSES = 4
        private const val RADIUS = 6
        private const val WORK = 20_000_000L
        private const val BYTES = 64L * 1024 * 1024
        private const val CONSULTATIONS = 25
        private const val GROUP_TURNS = 12
        private const val GROUP_SLICE_MS = 10L
        private const val GROUP_SLICE_WORK = 64L

        fun start(source: SourceProofContext, seed: Sample, cutoff: BigFraction, budget: SourceLpBudget,
            originalCheck: (Sample, BigFraction, ExecutionControl) -> Boolean,
            stop: ExecutionControl, aspiration: BigFraction = cutoff,
            groupSettings: TheoryParams? = null,
            paidRootRanking: SourceEvidence? = null): LinearCapacityExchange? {
            if (stop() || seed.numBoolVars != 0 || seed.numIntVars !in 2..96 || seed.numRealVars == 0 ||
                seed.exactReals == null || source.coordinateCount != seed.numIntVars + seed.numRealVars ||
                source.coordinateCount > 512 || source.premiseCount > 4_096 || !source.linearCoordinatesSupported() ||
                source.coordinates.count { it.kind == SourceCoordinate.Kind.Integer } != seed.numIntVars ||
                source.scope.objective?.sense != ObjectiveSense.MINIMIZE || !source.affineObjectiveAvailable ||
                source.premise("proximity-radius") != null || source.premise("proximity-target") != null
            ) return null
            val funding = budget.funding ?: return null
            val entries = 1L + source.premiseCount + source.coordinateCount
            if (funding.availableWork <= 32L * entries || !funding.reserveAllocation(128L * entries)) return null
            budget.observe(preparation = 32L * entries)
            val centers = BooleanArray(seed.numIntVars)
            for (id in centers.indices) {
                if (stop()) return null
                val value = seed.exactIntValue(id)
                if (value.signum() != 0 && value != BIG_ONE) return null
                centers[id] = value.signum() != 0
            }
            return LinearCapacityExchange(source, centers, cutoff, aspiration, budget, originalCheck,
                groupSettings, paidRootRanking).let { trial ->
                if (stop()) {
                    trial.close()
                    null
                } else trial
            }
        }
    }
}
