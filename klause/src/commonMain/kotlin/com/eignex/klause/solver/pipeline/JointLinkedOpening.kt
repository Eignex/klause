package com.eignex.klause.solver.pipeline

import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.lp.SourceLpBudget
import com.eignex.klause.lp.SourceLpFunding
import com.eignex.klause.lp.SparseSourceLpPolicy
import com.eignex.klause.lp.optimization.LinearAuthority
import com.eignex.klause.lp.optimization.LinearAuthorityResult
import com.eignex.klause.lp.optimization.LinearCapacitySupports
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
import com.eignex.klause.solver.result.TerminationReason
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import com.eignex.util.numbers.BigFraction
import kotlin.time.Duration.Companion.milliseconds
import kotlin.time.TimeSource

internal data class JointLinkedReplay(
    val stats: Map<String, String>,
    val checkedPoint: Sample?,
    val poseResults: Map<Int, String> = emptyMap(),
)

internal class JointLinkedOpening(
    val wide: ExactNeighborhoodCondition,
    val narrow: ExactNeighborhoodCondition,
    val scoped: SourceProofContext,
    val free: List<Int>,
    val exchanges: List<PaidCapacityExchange>,
    val center: Sample,
    val centerValue: BigFraction,
    val availableWork: Long,
    val remainingWork: Long,
    val remainingAllocation: Long,
    val remainingOperations: Int,
    val sliceRemainingNs: Long?,
    val ownerRemainingNs: Long?,
    private val source: SourceProofContext,
    private val objective: LinearObjective,
    private val params: TheoryParams,
    private val guidancePolicy: SparseSourceLpPolicy,
    private val boundOrdered: Boolean,
    private val supports: LinearCapacitySupports,
    private val originalCheck: (Sample, BigFraction, ExecutionControl) -> Boolean,
) {
    var liveWork = 0L
        private set
    var liveAllocation = 0L
        private set
    var liveNs = 0L
        private set
    var liveSlices = 0L
        private set
    var liveTerminal: String? = null
        private set

    fun record(work: Long, allocation: Long, nanos: Long, terminal: String?) {
        liveWork += work
        liveAllocation += allocation
        liveNs += nanos
        liveSlices++
        liveTerminal = terminal
    }

    fun checkSupport(): JointLinkedReplay = checkSupport(false, false)

    fun checkAvailableSupport(ranked: Boolean): JointLinkedReplay = checkSupport(true, ranked)

    private fun checkSupport(available: Boolean, ranked: Boolean): JointLinkedReplay {
        require(free.size <= 8 && scoped.scope.objective?.sense == ObjectiveSense.MINIMIZE)
        val target = requireNotNull(narrow.cutoff)
        val workLimit = if (available) availableWork else minOf(remainingWork, 512_000_000L)
        val allocationLimit = minOf(remainingAllocation, (if (available) 384L else 768L) * 1024 * 1024)
        val millis = if (available) minOf(1_000L, (ownerRemainingNs ?: 1_000_000_000L) / 1_000_000L)
            .coerceAtLeast(1L) else 90_000L
        val stop = ExecutionControl.after(millis.milliseconds)
        val funding = SourceLpFunding(workLimit, allocationLimit)
        val budget = SourceLpBudget(maxOperations = remainingOperations, funding = funding)
        val token = object : ExecutionControl() {
            override fun isCancelled() = stop() || funding.exhausted
            override fun deadline() = stop.deadline()
            override val accounting = WorkMeter { units -> funding.charge(units) }
        }
        val elapsed = TimeSource.Monotonic.markNow()
        val plan = if (ranked) JointCapacityPoseRank.prepare(source, center, supports, budget, token)
            ?: return JointLinkedReplay(mapOf("proposalDeclined" to "true", "work" to funding.spent.toString(),
                "allocation" to funding.allocated.toString()), null)
        else null
        val base = plan?.scope ?: scoped
        val coordinates = plan?.coordinates ?: free.map { SourceCoordinate(SourceCoordinate.Kind.Integer, it) }
        val original = base.scope.condition
        val lower = original.lower
        val upper = original.upper
        require(original.integerRowStorageEntries == 0L && exchanges.all { it.condition.integerRowStorageEntries == 0L })
        require(coordinates.all { coordinate ->
            val lo = base.premise("int/${coordinate.id}/lower")
            val hi = base.premise("int/${coordinate.id}/upper")
            lo != null && hi != null && lo.guardCount == 0 && hi.guardCount == 0 &&
                lo.integerPinCount == 0 && hi.integerPinCount == 0 &&
                lo.inequality.supportSize == 1 && lo.inequality.coefficient(coordinate) == BigFraction.MINUS_ONE &&
                hi.inequality.supportSize == 1 && hi.inequality.coefficient(coordinate) == BigFraction.ONE &&
                lo.inequality.rhs == BigFraction.ZERO && hi.inequality.rhs == BigFraction.ONE
        })
        val centerMask = coordinates.withIndex().fold(0) { mask, (bit, id) ->
            if (center.exactIntValue(id.id).signum() == 0) mask else mask or (1 shl bit)
        }
        val poses = plan?.poses ?: (0 until (1 shl free.size)).sortedBy { (it xor centerMask).countOneBits() }
        val outcomes = linkedMapOf<Int, String>()
        var accepted: Sample? = null
        var acceptedValue: BigFraction? = null
        var refuted = 0
        var bounded = 0
        var excluded = 0
        var unknown = 0
        var checkingWork = 0L
        var checkingNs = 0L
        LinearAuthority(budget, retainLp = true, guidancePolicy = guidancePolicy).use { authority ->
            for (mask in poses) {
                if (token()) break
                val work = 1L + original.coordinateRestrictionCount + 4L * coordinates.size
                val bytes = 256L + 128L * (original.coordinateRestrictionCount + coordinates.size)
                if (funding.remainingWork <= work || !funding.reserveAllocation(bytes)) break
                budget.observe(preparation = work)
                val pins = coordinates.mapIndexed { bit, id ->
                    id to if (mask and (1 shl bit) == 0) BigFraction.ZERO else BigFraction.ONE
                }
                if (pins.any { (id, value) ->
                        lower[id]?.let { value < it } == true || upper[id]?.let { value > it } == true
                    }
                ) {
                    excluded++
                    outcomes[mask] = "outside-scope"
                    continue
                }
                val posed = base.atScope(base.scope.copy(condition = original.copy(
                    lower = lower + pins, upper = upper + pins)))
                funding.grant(minOf(32_000_000L, funding.remainingWork))
                var previousWork: Long
                var result: LinearAuthorityResult
                do {
                    previousWork = funding.spent
                    result = authority.advance(posed, token, cuts = false)
                } while (result.paused && funding.spent > previousWork && !token() && !funding.paused)
                val mark = TimeSource.Monotonic.markNow()
                val before = funding.spent
                try {
                    val verifier = SourceEvidenceVerifier(posed.withLinearAuthority())
                    val evidence = result.evidence
                    val optimum = evidence?.claim as? SourceClaim.Optimal
                    val sample = result.incumbent ?: optimum?.sample
                    val value = sample?.let(objective::evaluateExact)
                    if (sample != null && value != null && value < target && value < centerValue &&
                        verifier.verify(SourceEvidence(posed.scope, SourceClaim.Witness(sample),
                            SourceDerivation.SourceWitness), token) == SourceEvidenceCheck.Checked &&
                        originalCheck(sample, value, token)
                    ) {
                        accepted = sample
                        acceptedValue = value
                        outcomes[mask] = "original-checked-improvement"
                        break
                    }
                    val bound = result.bound
                    val boundValue = ((bound?.claim as? SourceClaim.Bound)?.value as? SourceValue.Rational)?.value
                    val optimalValue = (optimum?.value as? SourceValue.Rational)?.value
                    when {
                        evidence != null && evidence.claim == SourceClaim.Refutation &&
                            verifier.verify(evidence, token) == SourceEvidenceCheck.Checked -> {
                            refuted++
                            outcomes[mask] = "checked-refutation"
                        }
                        bound != null && boundValue != null && boundValue >= target &&
                            verifier.verify(bound, token) == SourceEvidenceCheck.Checked -> {
                            bounded++
                            outcomes[mask] = "checked-bound:$boundValue"
                        }
                        evidence != null && optimalValue != null && optimalValue >= target &&
                            verifier.verify(evidence, token) == SourceEvidenceCheck.Checked -> {
                            bounded++
                            outcomes[mask] = "checked-optimum:$optimalValue"
                        }
                        else -> {
                            unknown++
                            outcomes[mask] = "unresolved"
                        }
                    }
                } finally {
                    checkingWork += funding.spent - before
                    checkingNs += mark.elapsedNow().inWholeNanoseconds
                }
            }
        }
        val closed = !ranked && excluded + bounded + refuted == poses.size
        return JointLinkedReplay(mapOf(
            "workLimit" to workLimit.toString(), "allocationLimit" to allocationLimit.toString(),
            "timeLimitMs" to millis.toString(), "scopeFree" to coordinates.joinToString(",") { it.id.toString() },
            "poseCount" to poses.size.toString(), "posesVisited" to outcomes.size.toString(),
            "checkedRefutations" to refuted.toString(), "checkedBounds" to bounded.toString(),
            "excluded" to excluded.toString(), "unknown" to unknown.toString(),
            "work" to funding.spent.toString(), "allocation" to funding.allocated.toString(),
            "operations" to budget.operations.toString(), "elapsedNs" to elapsed.elapsedNow().inWholeNanoseconds.toString(),
            "checkingWork" to checkingWork.toString(), "checkingNs" to checkingNs.toString(),
            "checkedImprovement" to (accepted != null).toString(), "value" to (acceptedValue?.toString() ?: "none"),
            "closedWithoutImprovement" to closed.toString(),
        ), accepted, outcomes)
    }

    /** Rebuilds the same scope with a fresh LP authority. Live costs include the retained authority. */
    fun replay(extended: Boolean): JointLinkedReplay {
        val cutoff = requireNotNull(narrow.cutoff)
        val target = if (cutoff < centerValue) cutoff else centerValue
        val workLimit = if (extended) minOf(remainingWork, 160_000_000L) else liveWork
        val byteLimit = if (extended) minOf(remainingAllocation, 384L * 1024 * 1024) else liveAllocation
        val millis = if (extended) 45_000L else ((liveNs + 999_999L) / 1_000_000L).coerceAtLeast(1L)
        val stop = ExecutionControl.after(millis.milliseconds)
        val replayParams = params.copy(timeout = stop, cancellation = ExecutionControl.Never,
            sourceIncumbentCompletion = false, sourceRefutationCenterStep = false)
        val funding = SourceLpFunding(workLimit, byteLimit)
        val state = OpenTheorySolveState(replayParams)
        val budget = SourceLpBudget(maxOperations = remainingOperations,
            funding = funding, onWork = state.smt::observeSourceLp)
        val authority = LinearAuthority(budget, retainLp = true, guidancePolicy = guidancePolicy,
            aggregateCuts = boundOrdered && params.sourceAggregateCuts)
        val mark = TimeSource.Monotonic.markNow()
        val sharing = LinearRepairGuidance()
        sharing.rememberCapacity(source, supports)
        val result = try {
            LinearAuthorityInvocation(scoped, replayParams, external = { center }, state = state,
                borrowedAuthority = authority, boundOrdered = boundOrdered, guidance = true, funding = funding,
                useSourceGap = false, guideIncumbent = true, capacityBranchGuidance = true,
                capacityBranchAllowNearOpen = true, capacitySupportSharing = sharing,
                capacitySupportParent = source).use { invocation ->
                var answer = invocation.runSlice(ExecutionControl.Never, 10L, 64L) { _, _ -> }
                while (answer == null && !stop()) {
                    val snapshot = invocation.snapshot(TerminationReason.BudgetExhausted)
                    if (snapshot.value?.let { it < target } == true) {
                        answer = snapshot
                    } else answer = invocation.runSlice(ExecutionControl.Never, 10L, 64L) { _, _ -> }
                }
                answer ?: invocation.snapshot(TerminationReason.Timeout)
            }
        } finally {
            authority.close()
            sharing.close()
        }
        val searchNs = mark.elapsedNow().inWholeNanoseconds
        val checking = TimeSource.Monotonic.markNow()
        var checkingWork = 0L
        val checkStop = ExecutionControl.after(10_000.milliseconds)
        val token = object : ExecutionControl() {
            override fun isCancelled() = checkStop() || checkingWork >= 10_000_000L
            override val accounting = WorkMeter { checkingWork += it }
        }
        val verifier = SourceEvidenceVerifier(scoped.withLinearAuthority())
        fun checkedWitness(sample: Sample, value: BigFraction): Boolean =
            verifier.verify(SourceEvidence(scoped.scope, SourceClaim.Witness(sample),
                SourceDerivation.SourceWitness), token) == SourceEvidenceCheck.Checked &&
                originalCheck(sample, value, token)
        val centerChecked = checkedWitness(center, centerValue)
        val candidate = result.incumbent?.takeIf { objective.evaluateExact(it) < target }
        val candidateValue = candidate?.let(objective::evaluateExact)
        val checked = candidate != null && candidateValue != null && checkedWitness(candidate, candidateValue)
        val terminal = result.terminal
        val verifiedTerminal = terminal != null && verifier.verify(terminal, token) == SourceEvidenceCheck.Checked
        val bound = result.bound
        val value = ((bound?.claim as? SourceClaim.Bound)?.value as? SourceValue.Rational)?.value
        val normalized = if (scoped.scope.objective?.sense == ObjectiveSense.MAXIMIZE) value?.negated() else value
        val checkedCutoffBound = bound != null && normalized != null && normalized >= target &&
            verifier.verify(bound, token) == SourceEvidenceCheck.Checked
        val closed = checkedCutoffBound || verifiedTerminal && (terminal?.claim == SourceClaim.Refutation ||
            (terminal?.claim is SourceClaim.Optimal && result.value?.let { it >= target } == true))
        return JointLinkedReplay(mapOf(
            "workLimit" to workLimit.toString(), "allocationLimit" to byteLimit.toString(),
            "timeLimitMs" to millis.toString(), "work" to funding.spent.toString(),
            "operationLimit" to remainingOperations.toString(), "operations" to budget.operations.toString(),
            "allocation" to funding.allocated.toString(), "searchNs" to searchNs.toString(),
            "checkingWork" to checkingWork.toString(), "checkingNs" to checking.elapsedNow().inWholeNanoseconds.toString(),
            "reason" to result.reason.name, "terminal" to (terminal?.claim?.let { it::class.simpleName } ?: "none"),
            "verifiedTerminal" to verifiedTerminal.toString(), "value" to (result.value?.toString() ?: "none"),
            "centerChecked" to centerChecked.toString(), "target" to target.toString(),
            "scopedBound" to (normalized?.toString() ?: "none"), "checkedCutoffBound" to checkedCutoffBound.toString(),
            "checkedImprovement" to checked.toString(), "closedWithoutImprovement" to closed.toString(),
            "strictCandidate" to (candidateValue?.toString() ?: "none"),
        ), candidate.takeIf { checked })
    }
}
