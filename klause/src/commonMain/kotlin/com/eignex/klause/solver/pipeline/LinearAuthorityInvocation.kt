package com.eignex.klause.solver.pipeline

import com.eignex.klause.backtrack.LP_WORK_PER_NODE
import com.eignex.klause.bnb.BnbBranchingMode
import com.eignex.klause.bnb.BnbConfig
import com.eignex.klause.bnb.BnbEngine
import com.eignex.klause.bnb.BnbTerminal
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.OptimalityTolerance
import com.eignex.klause.lp.SOURCE_LP_WORK_QUANTUM
import com.eignex.klause.lp.SourceLpBudget
import com.eignex.klause.lp.SourceLpFunding
import com.eignex.klause.lp.optimization.LinearAuthority
import com.eignex.klause.lp.optimization.LinearAuthorityCapture
import com.eignex.klause.lp.optimization.LinearAuthorityFeedbackRequest
import com.eignex.klause.lp.optimization.linearCoordinatesSupported
import com.eignex.klause.lp.optimization.withLinearAuthority
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.evidence.SourceClaim
import com.eignex.klause.solver.evidence.SourceDerivation
import com.eignex.klause.solver.evidence.SourceEvidence
import com.eignex.klause.solver.evidence.SourceEvidenceCheck
import com.eignex.klause.solver.evidence.SourceEvidenceVerifier
import com.eignex.klause.solver.evidence.SourceProofContext
import com.eignex.klause.solver.objective.OptimalityGap
import com.eignex.klause.solver.result.SolveStats
import com.eignex.klause.solver.result.TerminationReason
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.time.TimeSource

internal data class LinearInvocationResult(
    val terminal: SourceEvidence?,
    val bound: SourceEvidence?,
    val incumbent: Sample?,
    val value: BigFraction?,
    val reason: TerminationReason,
    val stats: SolveStats,
    val gapClosed: Boolean = false,
)

internal class LinearAuthorityInvocation(
    private val context: SourceProofContext,
    private val params: TheoryParams,
    private val external: () -> Sample? = { null },
    private val state: OpenTheorySolveState = OpenTheorySolveState(params),
    borrowedAuthority: LinearAuthority? = null,
    private val boundOrdered: Boolean = false,
    guidance: Boolean = false,
    private val funding: SourceLpFunding = borrowedAuthority?.funding
        ?: SourceLpFunding(params.sourceLpWorkLimit, params.sourceLpAllocationLimit),
    cuts: Boolean = boundOrdered && params.sourceCuts,
    activeRows: Boolean = false,
    onNumericalFeedback: ((SourceNumericalFeedbackResult) -> Unit)? = null,
    latestFeedback: Boolean = true,
    feedbackRequest: LinearAuthorityFeedbackRequest? = null,
    aggregateBranching: Boolean = false,
    private val onIncumbentImport: (() -> Unit)? = null,
    private val onIncumbentUse: (() -> Unit)? = null,
    private val observeExternalIncumbents: Boolean = false,
    private val repairGuidance: LinearRepairGuidance? = null,
    gap: OptimalityGap? = null,
    useSourceGap: Boolean = true,
    gapTolerance: OptimalityTolerance? = context.semantics?.effective?.optimalityTolerance,
    proofLearning: SourceProofLearning = SourceProofLearning.Disabled,
    branchingMode: BnbBranchingMode = BnbBranchingMode.RELIABILITY_PSEUDOCOST,
    private val clock: TimeSource.WithComparableMarks = TimeSource.Monotonic,
    numerical: ((SourceLpBudget, (Sample, BigFraction) -> Unit) -> NumericalLinearSearch)? = null,
) : AutoCloseable {
    init {
        require(borrowedAuthority?.funding == null || borrowedAuthority.funding === funding) {
            "borrowed linear authority has another work allowance"
        }
    }

    private val started = clock.markNow()
    private var closed = false
    private var currentStop = params.timeout.withAccounting(params.cancellation) or params.cancellation
    private val stop = object : ExecutionControl() {
        override fun isCancelled(): Boolean = closed || currentStop()
        override fun deadline() = currentStop.deadline()
        override val accounting get() = currentStop.accounting
        override val admission get() = admissionFrom(currentStop)
        override val workScheduled get() = currentStop.workScheduled
    }
    private var callback: (Sample, BigFraction) -> Unit = { _, _ -> }
    private var incumbent: Sample? = null
    private var value: BigFraction? = null
    private var incumbentRevision = 0L
    private var importedIncumbents = 0L
    private val externalOffers = mutableMapOf<String, Long>()
    private var importedIncumbent: Sample? = null
    private var consumedIncumbent: Sample? = null
    private var result: LinearInvocationResult? = null
    private var leavesChecked = 0L
    private var budgetExhausted = false

    private val budget = SourceLpBudget(
        maxOperations = params.sourceLpOperations,
        onWork = state.smt::observeSourceLp,
        funding = funding,
    )
    val numericalSearch = numerical?.invoke(budget) { sample, exact -> acceptOffer(sample, exact, external = false) }
    val isDone: Boolean get() = result != null
    val hasIncumbent: Boolean get() = incumbent != null
    val incumbentIsImported: Boolean get() = incumbent != null && incumbent === importedIncumbent
    fun captureTo(journal: LinearAuthorityCapture) = component.captureTo(journal)
    val work: Long get() = state.work.spent.let { it + minOf(funding.spent / LP_WORK_PER_NODE, Long.MAX_VALUE - it) }

    internal val component = LinearAuthorityTraversal(
        source = context,
        budget = budget,
        cancellation = stop,
        onIncumbent = ::offer,
        incumbent = {
            incumbent?.let { sample ->
                value?.let {
                    consumeImport(sample)
                    sample to it
                }
            }
        },
        borrowedAuthority = borrowedAuthority,
        useGuidance = boundOrdered || guidance || onNumericalFeedback != null,
        inheritBounds = boundOrdered,
        useCuts = cuts,
        useActiveRows = activeRows,
        onNumericalFeedback = onNumericalFeedback,
        latestFeedback = latestFeedback,
        feedbackRequest = feedbackRequest,
        aggregateBranching = aggregateBranching,
        repairGuidance = repairGuidance,
        gap = gap,
        useSourceGap = useSourceGap,
        gapTolerance = gapTolerance,
        proofLearning = proofLearning,
        numerical = numericalSearch,
        onNodeCheck = ::consumeNodeCheck,
    )

    private val bnbEngine = BnbEngine(
        adapter = component,
        config = BnbConfig(
            branchingMode = branchingMode,
            rootCutRounds = if (numericalSearch != null) params.sourceCuts else false,
            boundPruningTolerance = 0.0,
            dfsTieBreak = numericalSearch == null && !boundOrdered,
            preemptOnSliceDeadline = false,
            plungeLimit = when {
                numericalSearch != null -> 16
                boundOrdered -> 0
                else -> Int.MAX_VALUE
            },
        ),
        clock = clock,
    )

    val stats: SolveStats
        get() {
            val s = bnbEngine.stats
            val bnbStages = linkedMapOf(
                "bnbNodes" to s.nodesProcessed,
                "bnbNodeLpSolves" to s.nodeLpSolves,
                "bnbRootCutRounds" to (numericalSearch?.rootCutRounds?.toLong() ?: 0L),
                "bnbRootCutsAdded" to (numericalSearch?.rootCutsAdded?.toLong() ?: 0L),
                "bnbTotalLpIterations" to s.totalLpIterations,
                "bnbProbeLpIterations" to s.probeLpIterations,
                "bnbProbeCandidates" to s.probeCandidatesEvaluated,
                "bnbProbeInfeasibleFixings" to s.probeInfeasibleFixings,
                "bnbBranchPseudocost" to s.pseudocostDecisions,
                "bnbBranchProbe" to s.probeDecisions,
                "bnbBranchFallback" to s.fallbackDecisions,
                "bnbBranchAdapter" to s.adapterDecisions,
                "bnbPrunedBound" to s.prunedByBound,
                "bnbPrunedInfeasible" to s.prunedByInfeasibility,
                "bnbPrunedPropagation" to s.prunedByPropagation,
                "bnbPrunedCutoff" to s.prunedByCutoffBeforeSolve,
                "bnbPeakOpenNodes" to s.peakOpenNodes,
                "numericalFrontierPending" to bnbEngine.tree.openCount.toLong(),
                "numericalFrontierPeakPending" to s.peakOpenNodes,
                "numericalFundedWork" to funding.spent,
                "numericalFundedAllocation" to funding.allocated,
                "numericalImportedIncumbents" to importedIncumbents,
            )
            return SolveStats(
                run = SolveStats.EMPTY.run.copy(
                    backend = if (numericalSearch == null) "linear-authority" else "numerical-linear",
                    wallMs = started.elapsedNow().inWholeMilliseconds,
                    timedOut = params.timeout(),
                ),
                smt = state.smt.snapshot().let { snapshot ->
                    snapshot.copy(
                        completeSearchStages = snapshot.completeSearchStages.orEmpty() +
                            component.observations() + externalOffers + bnbStages,
                    )
                },
                openTheory = state.work.snapshot(),
                search = state.progress(null).copy(
                    nodes = com.eignex.kumulant.stat.summary.SumResult(s.nodesProcessed.toDouble()),
                    peakDepth = com.eignex.kumulant.stat.summary.MaxResult(s.maxDepth.toDouble()),
                    learning = bnbStages,
                ),
            )
        }

    fun run(onIncumbent: (Sample, BigFraction) -> Unit): LinearInvocationResult {
        while (true) {
            runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1, onIncumbent)?.let { return it }
        }
    }

    @Suppress("TooGenericExceptionCaught", "CyclomaticComplexMethod")
    fun runSlice(
        cancellation: ExecutionControl,
        millis: Long,
        work: Long,
        onIncumbent: (Sample, BigFraction) -> Unit,
    ): LinearInvocationResult? {
        result?.let { return it }
        check(!closed)
        currentStop = params.timeout.withAccounting(params.cancellation) or params.cancellation or cancellation
        callback = onIncumbent
        try {
            if (!context.affineObjectiveAvailable || !context.linearCoordinatesSupported()) {
                return finish(null, TerminationReason.Unsupported)
            }
            funding.grant(
                if (numericalSearch == null) {
                    maxOf(SOURCE_LP_WORK_QUANTUM, work.coerceIn(0L, 150_000L) * LP_WORK_PER_NODE)
                } else funding.remainingWork,
            )
            external()?.takeUnless { it === incumbent }?.let { sample ->
                val before = incumbentRevision
                offer(sample, external = true)
                if (incumbentRevision != before) {
                    importedIncumbents++
                    importedIncumbent = incumbent
                    onIncumbentImport?.invoke()
                }
            }
            if (stop()) {
                return finish(null, if (params.timeout()) TerminationReason.Timeout else TerminationReason.Cancelled)
            }
            if (funding.exhausted) return finish(null, TerminationReason.BudgetExhausted)

            val sliceNodes = if (work < 0L) -1L else work.coerceAtLeast(1L)
            val bnbResult = bnbEngine.runSlice(stop, millis, sliceNodes)

            numericalSearch?.let { search ->
                return when {
                    search.satisfactionComplete || search.unbounded != null ->
                        finish(null, TerminationReason.SearchExhausted)
                    bnbResult is BnbTerminal.Optimal -> {
                        val b = bnbResult.exactDualBound ?: BigFraction.ofDouble(bnbResult.dualBound)
                        if (b != null) search.recordBoundClosure(b)
                        finish(null, TerminationReason.SearchExhausted, gapClosed = bnbResult.gapClosed)
                    }
                    bnbResult is BnbTerminal.ExhaustedByCutoff -> {
                        val b = bnbResult.exactDualBound ?: BigFraction.ofDouble(bnbResult.dualBound)
                        if (b != null) search.recordBoundClosure(b)
                        finish(null, TerminationReason.SearchExhausted, gapClosed = bnbResult.gapClosed)
                    }
                    bnbResult is BnbTerminal.Infeasible ->
                        finish(null, TerminationReason.SearchExhausted)
                    bnbResult is BnbTerminal.Unbounded ->
                        finish(null, TerminationReason.SearchExhausted)
                    bnbResult is BnbTerminal.Stopped ->
                        finish(null, incompleteReason(bnbResult.reason))
                    bnbResult == null && !stop() && !funding.exhausted && !budgetExhausted &&
                        component.allocationStop == null -> null
                    else -> finish(null, incompleteReason())
                }
            }

            if (boundOrdered) component.updateGlobalBound()
            component.ray?.let { return finish(it, TerminationReason.SearchExhausted) }
            if (component.gapBound() != null) return finish(null, TerminationReason.SearchExhausted, gapClosed = true)

            return when (bnbResult) {
                null -> {
                    if (stop() || funding.exhausted || budgetExhausted || component.allocationStop != null) {
                        finish(null, incompleteReason())
                    } else null
                }
                is BnbTerminal.Optimal, is BnbTerminal.ExhaustedByCutoff, BnbTerminal.Infeasible -> {
                    val terminal = component.completed()
                    finish(terminal, if (terminal == null) incompleteReason() else TerminationReason.SearchExhausted)
                }
                is BnbTerminal.Unbounded -> {
                    finish(component.ray, if (component.ray !=
                        null) TerminationReason.SearchExhausted else incompleteReason())
                }
                is BnbTerminal.Stopped -> finish(null, incompleteReason(bnbResult.reason))
            }
        } catch (failure: Throwable) {
            try {
                close()
            } catch (cleanup: Throwable) {
                failure.addSuppressed(cleanup)
            }
            throw failure
        } finally {
            callback = { _, _ -> }
            currentStop = params.timeout.withAccounting(params.cancellation) or params.cancellation
        }
    }

    private fun consumeNodeCheck(): Boolean {
        if (leavesChecked >= params.maxLeaves || !state.work.theoryCheck()) {
            budgetExhausted = true
            return false
        }
        val remaining = state.remainingDecisions()
        if (remaining <= 0L) {
            budgetExhausted = true
            return false
        }
        if (leavesChecked > 0L) {
            state.decisionBudget.consume()
        }
        leavesChecked++
        return true
    }

    private fun incompleteReason(fallback: TerminationReason? = null): TerminationReason = when {
        params.timeout() -> TerminationReason.Timeout
        stop() -> TerminationReason.Cancelled
        funding.exhausted || component.operationDenied || budgetExhausted ||
            !state.work.hasAllowance() || state.remainingDecisions() <= 0L -> TerminationReason.BudgetExhausted
        else -> component.allocationStop ?: numericalSearch?.stopReason ?: fallback ?: TerminationReason.Unsupported
    }

    private fun offer(sample: Sample) = offer(sample, external = false)

    private fun consumeImport(sample: Sample) {
        if (sample === importedIncumbent && sample !== consumedIncumbent) {
            consumedIncumbent = sample
            onIncumbentUse?.invoke()
        }
    }

    private fun observeExternalOffer(external: Boolean, stage: String) {
        if (external && observeExternalIncumbents) {
            val key = "numericalExternal$stage"
            externalOffers[key] = (externalOffers[key] ?: 0L) + 1L
        }
    }

    private fun offer(sample: Sample, external: Boolean) {
        val exact = workingValue(sample, external, stop) ?: return
        acceptOffer(sample, exact, external)
    }

    private fun workingValue(sample: Sample, external: Boolean, checking: ExecutionControl): BigFraction? {
        if (checking()) {
            observeExternalOffer(external, "Stopped")
            return null
        }
        if (sample.exactReals == null && context.objective.keys.any {
                it.kind == com.eignex.klause.solver.evidence.SourceCoordinate.Kind.Real
            }
        ) {
            observeExternalOffer(external, "MissingExactReals")
            return null
        }
        val checked = SourceEvidenceVerifier(context.withLinearAuthority()).verify(
            SourceEvidence(context.scope, SourceClaim.Witness(sample), SourceDerivation.SourceWitness),
            checking,
        )
        if (checked != SourceEvidenceCheck.Checked) {
            observeExternalOffer(
                external,
                if (checked is SourceEvidenceCheck.Rejected) "PointRejected" else "PointUnavailable",
            )
            return null
        }
        val exact = context.linearValue(sample, checking)
        if (exact == null) {
            observeExternalOffer(external, "ObjectiveUnavailable")
        }
        return exact
    }

    private fun acceptOffer(sample: Sample, exact: BigFraction, external: Boolean) {
        val standing = value
        val minimizes = context.scope.objective?.sense != ObjectiveSense.MAXIMIZE
        if (standing != null && if (minimizes) exact >= standing else exact <= standing) {
            observeExternalOffer(external, "NotImproving")
            return
        }
        incumbent = sample
        importedIncumbent = null
        value = exact
        incumbentRevision++
        observeExternalOffer(external, "Accepted")
        val minExact = if (minimizes) exact else exact.negated()
        bnbEngine.acceptIncumbent(minExact.toDouble(), minExact, sample)
        callback(sample, exact)
    }

    val objectiveBound: SourceEvidence? get() = component.rootBound

    fun snapshot(reason: TerminationReason): LinearInvocationResult = result
        ?: LinearInvocationResult(null, component.rootBound, incumbent, value, reason, stats)

    private fun finish(
        terminal: SourceEvidence?,
        reason: TerminationReason,
        gapClosed: Boolean = false,
    ): LinearInvocationResult {
        val cancelled = stop()
        val accepted = terminal?.takeUnless { cancelled }
        val stopped = if (cancelled) {
            if (params.timeout()) TerminationReason.Timeout else TerminationReason.Cancelled
        } else reason
        result = LinearInvocationResult(
            accepted, component.rootBound, incumbent, value, stopped, stats, gapClosed && !cancelled,
        )
        return requireNotNull(result)
    }

    override fun close() {
        if (closed) return
        closed = true
        try {
            component.close()
        } finally {
            callback = { _, _ -> }
        }
    }
}
