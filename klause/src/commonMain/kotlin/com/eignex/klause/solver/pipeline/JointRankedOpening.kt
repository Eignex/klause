package com.eignex.klause.solver.pipeline

import com.eignex.klause.lp.SourceLpBudget
import com.eignex.klause.lp.SourceLpFunding
import com.eignex.klause.lp.SparseSourceLpPolicy
import com.eignex.klause.lp.optimization.LinearAuthority
import com.eignex.klause.lp.optimization.LinearCapacityTopology
import com.eignex.klause.lp.optimization.atScope
import com.eignex.klause.lp.optimization.withLinearAuthority
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.evidence.SourceClaim
import com.eignex.klause.solver.evidence.SourceCoordinate
import com.eignex.klause.solver.evidence.SourceDerivation
import com.eignex.klause.solver.evidence.SourceEvidence
import com.eignex.klause.solver.evidence.SourceEvidenceCheck
import com.eignex.klause.solver.evidence.SourceEvidenceVerifier
import com.eignex.klause.solver.evidence.SourceProofContext
import com.eignex.klause.solver.evidence.SourceValue
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import com.eignex.util.numbers.BigFraction
import kotlin.time.Duration.Companion.milliseconds
import kotlin.time.TimeSource

internal data class JointRankedReplay(
    val stats: Map<String, String>,
    val outcomes: Map<String, String>,
    val checkedPoint: Sample?,
)

internal class JointMixedReplaySource(
    val source: SourceProofContext,
    private val originalCheck: (Sample, BigFraction, ExecutionControl) -> Boolean,
) {
    fun replayMixedCandidate(center: Sample, candidate: Sample, pins: IntArray, cutoff: BigFraction,
        target: BigFraction, work: Long, allocation: Long, operations: Int, wallNs: Long,
        receiverNs: Long, integral: Boolean, reuseInherited: Boolean): JointRankedReplay =
        JointMixedResidual.compareCandidate(source, center, candidate, pins, cutoff, target,
            work, allocation, operations, wallNs, receiverNs, integral, reuseInherited, originalCheck)

    fun replayMixed(frozenCenter: Sample, pins: IntArray, frozenCutoff: BigFraction, work: Long,
        allocation: Long, operations: Int, wallNs: Long, ranked: Boolean, chainWider: Boolean?,
        frontierPasses: Int, receiverNs: Long?, shortCircuit: Boolean, rationalRows: Boolean,
        suffixBounds: Boolean, windows: Int, keepCursor: Boolean): JointRankedReplay =
        JointMixedResidual.compare(source, frozenCenter, pins, frozenCutoff, work, allocation, operations,
            wallNs, ranked, chainWider, frontierPasses, receiverNs, shortCircuit, rationalRows, suffixBounds,
            windows, keepCursor, originalCheck)
}

internal class JointRankedOpening(
    val source: SourceProofContext,
    val condition: ExactNeighborhoodCondition,
    val center: Sample,
    val cutoff: BigFraction,
    private val topology: LinearCapacityTopology,
    val availableWork: Long,
    val remainingWork: Long,
    val remainingAllocation: Long,
    val remainingOperations: Int,
    val sliceRemainingNs: Long?,
    val ownerRemainingNs: Long?,
    private val policy: SparseSourceLpPolicy,
    private val objective: LinearObjective,
    private val originalCheck: (Sample, BigFraction, ExecutionControl) -> Boolean,
) {
    val centerValue: BigFraction get() = objective.evaluateExact(center)
    val links: List<List<Int>> get() = List(center.numIntVars) { id ->
        buildList { topology.forEachLinked(id, ::add) }
    }

    fun checkCenter(): Map<String, String> {
        val funding = SourceLpFunding(1_000_000L, 4_194_304L)
        val wall = ExecutionControl.after(1_000L.milliseconds)
        val stop = object : ExecutionControl() {
            override fun isCancelled() = wall() || funding.exhausted
            override fun deadline() = wall.deadline()
            override val accounting = WorkMeter { units -> funding.charge(units) }
        }
        val exact = SourceEvidence(source.scope, SourceClaim.Witness(center), SourceDerivation.SourceWitness)
        val verified =
            SourceEvidenceVerifier(source.withLinearAuthority()).verify(exact, stop) == SourceEvidenceCheck.Checked &&
            originalCheck(center, centerValue, stop)
        return mapOf("checked" to verified.toString(), "work" to funding.spent.toString(),
            "allocation" to funding.allocated.toString())
    }

    fun replay(shared: Boolean): JointRankedReplay {
        val elapsed = TimeSource.Monotonic.markNow()
        val millis = minOf(1_000L, (ownerRemainingNs ?: 1_000_000_000L) / 1_000_000L).coerceAtLeast(0L)
        val wall = ExecutionControl.after(millis.milliseconds)
        val funding = SourceLpFunding(availableWork, remainingAllocation)
        funding.grant(availableWork)
        val budget = SourceLpBudget(maxOperations = remainingOperations, funding = funding)
        val stop = object : ExecutionControl() {
            override fun isCancelled() = wall() || funding.exhausted || budget.operationDenied
            override fun deadline() = wall.deadline()
            override val accounting = WorkMeter { units -> funding.charge(units) }
        }
        var decline = "none"
        val plan = JointCapacityPoseRank.prepare(source, center, topology, budget, stop, shared) { decline = it }
        val setupWork = funding.spent
        val setupAllocation = funding.allocated
        val generated = plan?.poses.orEmpty()
        val ordered = linkedSetOf<List<Int>>()
        var geometry = "not-requested"
        if (decline == "NoSaving") geometry = collectGeometry(shared, ordered, budget, stop)
        val geometryWork = funding.spent - setupWork
        val geometryAllocation = funding.allocated - setupAllocation
        val flips = if (plan != null) generated.take(12).map { mask ->
            plan.coordinates.mapIndexedNotNull { bit, id ->
                val one = mask and (1 shl bit) != 0
                id.id.takeIf { one != (center.exactIntValue(it).signum() != 0) }
            }
        } else ordered.toList()
        val outcomes = linkedMapOf<String, String>()
        var accepted: Sample? = null
        var checkedWork = 0L
        var checkedAllocation = 0L
        LinearAuthority(budget, retainLp = true, guidancePolicy = policy).use { authority ->
            for (flipped in flips) {
                if (stop()) break
                val scope = pose(flipped, budget) ?: break
                var previous: Long
                var result = authority.advance(scope, stop, cuts = false)
                while (result.paused && !stop()) {
                    previous = funding.spent
                    result = authority.advance(scope, stop, cuts = false)
                    if (funding.spent == previous) break
                }
                val beforeCheck = funding.spent
                val beforeCheckAllocation = funding.allocated
                val verifier = SourceEvidenceVerifier(scope.withLinearAuthority())
                val exact = result.evidence
                val optimum = exact?.claim as? SourceClaim.Optimal
                val sample = result.incumbent ?: optimum?.sample
                val value = sample?.let(objective::evaluateExact)
                val bound = result.bound
                val boundValue = ((bound?.claim as? SourceClaim.Bound)?.value as? SourceValue.Rational)?.value
                val verdict = when {
                    sample != null && value != null && value < cutoff && value < centerValue &&
                        verifier.verify(SourceEvidence(scope.scope, SourceClaim.Witness(sample),
                            SourceDerivation.SourceWitness), stop) == SourceEvidenceCheck.Checked &&
                        originalCheck(sample, value, stop) -> {
                        accepted = sample
                        "original-checked-improvement:$value"
                    }
                    exact != null && exact.claim == SourceClaim.Refutation &&
                        verifier.verify(exact, stop) == SourceEvidenceCheck.Checked -> "checked-refutation"
                    bound != null && boundValue != null && boundValue >= cutoff &&
                        verifier.verify(bound, stop) == SourceEvidenceCheck.Checked -> "checked-bound:$boundValue"
                    exact != null && (optimum?.value as? SourceValue.Rational)?.value?.let { it >= cutoff } == true &&
                        verifier.verify(exact, stop) == SourceEvidenceCheck.Checked -> "checked-optimum:${optimum.value}"
                    else -> "unresolved"
                }
                checkedWork += funding.spent - beforeCheck
                checkedAllocation += funding.allocated - beforeCheckAllocation
                outcomes[flipped.sorted().joinToString(",")] = verdict
                if (accepted != null) break
            }
        }
        val qualified = geometry == "complete" || (plan != null && generated.size <= 12)
        return JointRankedReplay(mapOf(
            "decline" to decline, "setupWork" to setupWork.toString(), "setupAllocation" to setupAllocation.toString(),
            "workLimit" to availableWork.toString(), "allocationLimit" to remainingAllocation.toString(),
            "operationLimit" to remainingOperations.toString(), "wallLimitMs" to millis.toString(),
            "generatedPoses" to generated.size.toString(), "geometryCoverage" to geometry,
            "geometricPoses" to ordered.size.toString(), "geometryWork" to geometryWork.toString(),
            "geometryAllocation" to geometryAllocation.toString(), "checkedWork" to checkedWork.toString(),
            "checkedAllocation" to checkedAllocation.toString(), "totalWork" to funding.spent.toString(),
            "totalAllocation" to funding.allocated.toString(), "operations" to budget.operations.toString(),
            "elapsedNs" to elapsed.elapsedNow().inWholeNanoseconds.toString(),
            "exhausted" to funding.exhausted.toString(), "operationDenied" to budget.operationDenied.toString(),
            "wallExpired" to wall().toString(), "checkedImprovement" to (accepted != null).toString(),
            "closedWithoutImprovement" to (qualified && outcomes.size == flips.size &&
                outcomes.values.all { it.startsWith("checked-") }).toString(),
        ), outcomes, accepted)
    }

    private fun collectGeometry(shared: Boolean, poses: MutableSet<List<Int>>, budget: SourceLpBudget,
        stop: ExecutionControl): String {
        val funding = checkNotNull(budget.funding)
        val columns = center.numIntVars
        val work = 1L + 8L * columns * columns
        val bytes = 4096L + 64L * columns * columns
        if (stop() || funding.availableWork <= work || !funding.reserveAllocation(bytes)) return "unfunded"
        budget.observe(preparation = work)
        val choices = List(columns) { mutableListOf<Int>() }
        val active = BooleanArray(columns) { center.exactIntValue(it).signum() != 0 }
        for (closing in active.indices) {
            if (stop()) return "stopped"
            if (active[closing]) topology.forEachLinked(closing) { opening ->
                if (!active[opening]) choices[opening] += closing
            }
        }
        fun add(opening: Int, vararg closures: Int): Boolean {
            if (stop() || poses.size >= 128 || funding.availableWork <= 32L ||
                !funding.reserveAllocation(160L)) return false
            budget.observe(preparation = 32L)
            poses += closures.toList() + opening
            return true
        }
        for ((opening, closings) in choices.withIndex()) {
            for (a in closings.indices) {
                if (!shared && !add(opening, closings[a])) return "bounded"
                if (shared) for (b in a + 1 until closings.size) {
                    if (!add(opening, closings[a], closings[b])) return "bounded"
                    for (c in b + 1 until closings.size) {
                        if (!add(opening, closings[a], closings[b], closings[c])) return "bounded"
                    }
                }
            }
        }
        return "complete"
    }

    private fun pose(flips: List<Int>, budget: SourceLpBudget): SourceProofContext? {
        val funding = checkNotNull(budget.funding)
        val restrictions = source.scope.condition
        val columns = center.numIntVars
        val work = 1L + restrictions.coordinateRestrictionCount + 4L * columns
        if (funding.availableWork <= work ||
            !funding.reserveAllocation(256L + 128L * (restrictions.coordinateRestrictionCount + columns))) return null
        budget.observe(preparation = work)
        val pins = (0 until columns).associate { id ->
            val active = center.exactIntValue(id).signum() != 0
            SourceCoordinate(SourceCoordinate.Kind.Integer, id) to
                if (active xor (id in flips)) BigFraction.ONE else BigFraction.ZERO
        }
        if (pins.any { (id, value) -> restrictions.lower[id]?.let { value < it } == true ||
                restrictions.upper[id]?.let { value > it } == true }) return null
        return source.atScope(source.scope.copy(condition = restrictions.copy(
            lower = restrictions.lower + pins, upper = restrictions.upper + pins)))
    }
}
