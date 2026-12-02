package com.eignex.klause.solver.pipeline

import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.lp.SourceLpBudget
import com.eignex.klause.lp.SourceLpFunding
import com.eignex.klause.lp.SparseSourceLpPolicy
import com.eignex.klause.lp.optimization.LinearAuthority
import com.eignex.klause.lp.optimization.LinearCapacitySupports
import com.eignex.klause.lp.optimization.withLinearAuthority
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.evidence.SourceClaim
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

internal data class JointLinkedReplay(val stats: Map<String, String>, val checkedPoint: Sample?)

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
