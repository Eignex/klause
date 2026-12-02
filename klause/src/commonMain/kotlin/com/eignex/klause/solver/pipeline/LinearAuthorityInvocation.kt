package com.eignex.klause.solver.pipeline

import com.eignex.klause.backtrack.LP_WORK_PER_NODE
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.OptimalityTolerance
import com.eignex.klause.lp.SOURCE_LP_WORK_QUANTUM
import com.eignex.klause.lp.SourceLpBudget
import com.eignex.klause.lp.SourceLpFunding
import com.eignex.klause.lp.optimization.LinearAuthority
import com.eignex.klause.lp.optimization.LinearAuthorityCapture
import com.eignex.klause.lp.optimization.LinearAuthorityFeedbackRequest
import com.eignex.klause.lp.optimization.LinearCapacitySupports
import com.eignex.klause.lp.optimization.linearCoordinatesSupported
import com.eignex.klause.lp.optimization.withLinearAuthority
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.evidence.SourceClaim
import com.eignex.klause.solver.evidence.SourceCoordinate
import com.eignex.klause.solver.evidence.SourceDerivation
import com.eignex.klause.solver.evidence.SourceEvidence
import com.eignex.klause.solver.evidence.SourceEvidenceCheck
import com.eignex.klause.solver.evidence.SourceEvidenceVerifier
import com.eignex.klause.solver.evidence.SourceProofContext
import com.eignex.klause.solver.objective.OptimalityGap
import com.eignex.klause.solver.result.SolveStats
import com.eignex.klause.solver.result.TerminationReason
import com.eignex.klause.solver.search.BooleanBranching
import com.eignex.klause.solver.search.ComponentResult
import com.eignex.klause.solver.search.HeuristicBooleanBranching
import com.eignex.klause.solver.search.SearchAtomRegistry
import com.eignex.klause.solver.search.SearchComponentSet
import com.eignex.klause.solver.search.SearchFrontierRun
import com.eignex.klause.solver.search.SearchRunEvent
import com.eignex.klause.solver.search.SearchSolveParams
import com.eignex.klause.solver.search.Vsids
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import kotlin.time.ComparableTimeMark
import kotlin.time.Duration.Companion.milliseconds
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
    supportBranching: Boolean = boundOrdered && params.sourceCutBranching,
    onNumericalFeedback: ((SourceNumericalFeedbackResult) -> Unit)? = null,
    latestFeedback: Boolean = true,
    feedbackRequest: LinearAuthorityFeedbackRequest? = null,
    aggregateBranching: Boolean = false,
    private val onIncumbentImport: (() -> Unit)? = null,
    private val onIncumbentUse: (() -> Unit)? = null,
    private val observeExternalIncumbents: Boolean = false,
    sharedCompletions: LinearIncumbentSharing? = null,
    private val incumbentCompletionCheck: ((Sample, BigFraction, ExecutionControl) -> Boolean)? = null,
    repairGuidance: LinearRepairGuidance? = null,
    private val gap: OptimalityGap? = null,
    useSourceGap: Boolean = true,
    gapTolerance: OptimalityTolerance? = context.semantics?.effective?.optimalityTolerance,
    private val guideIncumbent: Boolean = params.sourceIncumbentCompletion,
    private val capacityExchanges: Boolean = false,
    private val groupedCapacityExchanges: Boolean = false,
    private val capacityBranchGuidance: Boolean = false,
    private val useExistingGrant: Boolean = false,
    private val containingPause: () -> Boolean = { false },
) : AutoCloseable {
    init {
        require(borrowedAuthority?.funding == null || borrowedAuthority.funding === funding) {
            "borrowed linear authority has another work allowance"
        }
    }
    private val started = TimeSource.Monotonic.markNow()
    private var closed = false
    private var currentStop = params.timeout.withAccounting(params.cancellation) or params.cancellation
    private val stop = object : ExecutionControl() {
        override fun isCancelled(): Boolean = closed || currentStop()
        override fun deadline() = currentStop.deadline()
        override val accounting get() = currentStop.accounting
        override val admission get() = admissionFrom(currentStop)
    }
    private var sliceEnd: ComparableTimeMark? = null
    private var endWork = Long.MAX_VALUE
    private var startWork = 0L
    private var callback: (Sample, BigFraction) -> Unit = { _, _ -> }
    private var incumbent: Sample? = null
    private var value: BigFraction? = null
    private var incumbentRevision = 0L
    private var importedIncumbents = 0L
    private var guidedFrontierRanks = 0L
    private val externalOffers = mutableMapOf<String, Long>()
    private var importedIncumbent: Sample? = null
    private var consumedIncumbent: Sample? = null
    private var capacitySeed: Sample? = null
    private var capacityAttempts = 0
    private var capacityExchange: LinearCapacityExchange? = null
    private var capacityBranchSeed: Sample? = null
    private var capacityBranchSupports: LinearCapacitySupports? = null
    private var capacityBranchAttempts = 0
    private var capacityBranchPreferredSeed: Sample? = null
    private var result: LinearInvocationResult? = null
    private val budget = SourceLpBudget(maxOperations = params.sourceLpOperations,
        onWork = state.smt::observeSourceLp, funding = funding)
    private val completion = if (params.sourceIncumbentCompletion)
        LinearIncumbentCompletion(budget, incumbentCompletionCheck, sharedCompletions) { stage, count ->
            val key = "numericalExternalCompletion$stage"
            externalOffers[key] = (externalOffers[key] ?: 0L) + count
        } else null
    val isDone: Boolean get() = result != null
    val hasIncumbent: Boolean get() = incumbent != null
    val incumbentIsImported: Boolean get() = incumbent != null && incumbent === importedIncumbent
    fun captureTo(journal: LinearAuthorityCapture) = component.captureTo(journal)
    val work: Long get() = state.work.spent.let { it + minOf(funding.spent / LP_WORK_PER_NODE, Long.MAX_VALUE - it) }
    val stats: SolveStats get() = SolveStats(
        run = SolveStats.EMPTY.run.copy(backend = "linear-authority",
            wallMs = started.elapsedNow().inWholeMilliseconds, timedOut = params.timeout()),
        smt = state.smt.snapshot().let { snapshot ->
            snapshot.copy(
                completeSearchStages = snapshot.completeSearchStages.orEmpty() + component.observations() +
                    externalOffers +
                    mapOf("numericalFundedWork" to funding.spent, "numericalFundedAllocation" to funding.allocated,
                        "numericalImportedIncumbents" to importedIncumbents,
                        "numericalIncumbentFrontierRanks" to guidedFrontierRanks) +
                    (frontier?.let {
                        mapOf("numericalFrontierPending" to it.pending.toLong(),
                            "numericalFrontierPeakPending" to it.peakPending.toLong())
                    } ?: emptyMap()))
        },
        openTheory = state.work.snapshot(),
        search = state.progress(if (closed) null else session))
    private val component = LinearAuthorityTraversal(context,
        budget, stop, ::paused, ::offer,
        {
            incumbent?.let { sample ->
                value?.let {
                    consumeImport(sample)
                    sample to it
                }
            }
        }, borrowedAuthority = borrowedAuthority,
        useGuidance = boundOrdered || guidance || supportBranching || onNumericalFeedback != null,
        inheritBounds = boundOrdered, useCuts = cuts,
        useActiveRows = activeRows, useRefutationReuse = params.sourceRefutationReuse,
        propagateRefutations = params.sourceRefutationPropagation, useSupportBranching = supportBranching,
        pointCuts = boundOrdered && params.sourcePointCuts, onNumericalFeedback = onNumericalFeedback,
        aggregateCuts = boundOrdered && params.sourceAggregateCuts, latestFeedback = latestFeedback,
        feedbackRequest = feedbackRequest, aggregateBranching = aggregateBranching, repairGuidance = repairGuidance,
        gap = gap, useSourceGap = useSourceGap, gapTolerance = gapTolerance,
        guideIncumbent = guideIncumbent,
        capacityDirection = if (capacityBranchGuidance && guideIncumbent) ::capacityDirection else null)
    private val session = SearchComponentSet(listOf(component)).session(params.maxLeaves, stop,
        atoms = if (params.sourceRefutationPropagation) SearchAtomRegistry(
            context.coordinates.filter {
                it.kind == com.eignex.klause.solver.evidence.SourceCoordinate.Kind.Boolean
            }.maxOfOrNull { it.id + 1 } ?: 0) else null).also {
        it.bindOpenTheoryWork(state.work)
    }
    private var initialized = false
    private val branching = if (params.openBranching != OpenBranching.Activity)
        BooleanBranching.SourceOrder(context.coordinates.count {
            it.kind == com.eignex.klause.solver.evidence.SourceCoordinate.Kind.Boolean
        }) else HeuristicBooleanBranching(Vsids(), context.coordinates.count {
        it.kind == com.eignex.klause.solver.evidence.SourceCoordinate.Kind.Boolean
    })
    private val run = if (boundOrdered) null else session.openRun(context.coordinates.count {
        it.kind == com.eignex.klause.solver.evidence.SourceCoordinate.Kind.Boolean
    }, SearchSolveParams(state.remainingDecisions()), decisionBudget = state.decisionBudget,
        booleanBranching = branching, nodePolicy = component)
    private val frontier = if (!boundOrdered) null else SearchFrontierRun(
        session, SearchSolveParams(state.remainingDecisions()), branching, component, state.decisionBudget,
        ::frontierRank, Comparator { left, right ->
            val depth = left.first.compareTo(right.first)
            when {
                depth != 0 -> depth
                left.second == null && right.second == null -> 0
                left.second == null -> -1
                right.second == null -> 1
                else -> requireNotNull(left.second).compareTo(requireNotNull(right.second))
            }
        }, ::paused, { incumbentRevision },
    )

    private fun frontierRank(): Pair<Int, BigFraction?> {
        val depth = if (guideIncumbent && incumbent != null) session.decisionLevel else 0
        if (depth > 0) guidedFrontierRanks++
        return -depth to component.frontierRank()
    }

    fun run(onIncumbent: (Sample, BigFraction) -> Unit): LinearInvocationResult {
        while (true) {
            runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1, onIncumbent)?.let { return it }
        }
    }

    @Suppress("TooGenericExceptionCaught") // Callback failure retires the invocation and preserves cleanup failures.
    fun runSlice(
        cancellation: ExecutionControl,
        millis: Long,
        work: Long,
        onIncumbent: (Sample, BigFraction) -> Unit,
    ): LinearInvocationResult? {
        result?.let { return it }
        check(!closed)
        currentStop = params.timeout.withAccounting(params.cancellation) or params.cancellation or cancellation
        sliceEnd = if (millis == Long.MAX_VALUE) null else TimeSource.Monotonic.markNow() + millis.milliseconds
        startWork = this.work
        endWork = if (work < 0) Long.MAX_VALUE else this.work + minOf(work, Long.MAX_VALUE - this.work)
        callback = onIncumbent
        try {
            if (!context.affineObjectiveAvailable || !context.linearCoordinatesSupported()) {
                return finish(null, TerminationReason.Unsupported)
            }
            if (!useExistingGrant) {
                funding.grant(maxOf(SOURCE_LP_WORK_QUANTUM, work.coerceIn(0L, 150_000L) * LP_WORK_PER_NODE))
            }
            external()?.takeUnless { it === incumbent }?.let { sample ->
                val before = incumbentRevision
                val completed = if (completion != null)
                    completion.complete(context, sample, stop) else sample
                if (completed != null && completed !== incumbent) offer(completed, external = true)
                if (incumbentRevision != before) {
                    importedIncumbents++
                    importedIncumbent = incumbent
                    onIncumbentImport?.invoke()
                }
            }
            if (stop()) return finish(null, if (params.timeout()) TerminationReason.Timeout
            else TerminationReason.Cancelled)
            if (funding.exhausted) return finish(null, TerminationReason.BudgetExhausted)
            if (capacityExchanges) {
                if (advanceCapacity()) return null
                if (stop()) return finish(null, if (params.timeout()) TerminationReason.Timeout
                else TerminationReason.Cancelled)
                if (funding.exhausted) return finish(null, TerminationReason.BudgetExhausted)
            }
            if (!initialized) {
                initialized = true
                if (session.initialize() !is ComponentResult.Consistent) {
                    return finish(null, TerminationReason.Unsupported)
                }
            }
            val event = frontier?.next() ?: checkNotNull(run).next()
            if (boundOrdered) component.updateGlobalBound()
            component.ray?.let { return finish(it, TerminationReason.SearchExhausted) }
            if (component.gapBound() != null) return finish(null, TerminationReason.SearchExhausted, gapClosed = true)
            return when (event) {
                SearchRunEvent.Paused -> {
                    if (stop() || funding.exhausted || component.allocationStop != null) {
                        finish(null, incompleteReason())
                    } else null
                }
                SearchRunEvent.Exhausted -> {
                    val terminal = component.completed()
                    finish(terminal, if (terminal == null) incompleteReason() else TerminationReason.SearchExhausted)
                }
                is SearchRunEvent.Indeterminate -> finish(null,
                    if (event == SearchRunEvent.Indeterminate.Budget) TerminationReason.BudgetExhausted
                    else incompleteReason())
                is SearchRunEvent.Satisfied ->
                    error("linear authority resolves an optimized node before model assembly")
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

    private fun incompleteReason(): TerminationReason = when {
        funding.exhausted || component.operationDenied || session.workExhausted() ||
            session.checkBudgetExhausted() || session.decisionBudgetExhausted() -> TerminationReason.BudgetExhausted
        else -> component.allocationStop ?: TerminationReason.Unsupported
    }

    private fun paused(): Boolean = containingPause() ||
        (work > startWork && (work >= endWork || sliceEnd?.hasPassedNow() == true))

    private fun offer(sample: Sample) = offer(sample, external = false)

    private fun consumeImport(sample: Sample) {
        if (sample === importedIncumbent && sample !== consumedIncumbent) {
            consumedIncumbent = sample
            onIncumbentUse?.invoke()
        }
    }

    private fun capacityDirection(coordinate: SourceCoordinate, fractional: BigFraction): Boolean? {
        val seed = importedIncumbent?.takeIf { it === incumbent && it !== capacityBranchPreferredSeed } ?: return null
        if (seed.numIntVars !in 2..96 || coordinate.id !in 0 until seed.numIntVars || context.coordinateCount > 512 ||
            context.premiseCount > 4_096 || stop() || paused()
        ) return null
        val upper = fractional + fractional > BigFraction.ONE
        if (upper == (seed.exactIntValue(coordinate.id) == BIG_ONE)) return null
        if (seed !== capacityBranchSeed) {
            if (capacityBranchAttempts == 2 || !funding.reserveAllocation(32L * seed.numIntVars)) return null
            val checking = stop or ExecutionControl { paused() || funding.paused }
            val before = funding.spent
            capacityBranchAttempts++
            capacityBranchSeed = seed
            capacityBranchSupports = null
            budget.observe(preparation = 64L * seed.numIntVars)
            val center = BooleanArray(seed.numIntVars) { seed.exactIntValue(it) == BIG_ONE }
            val graph = LinearCapacitySupports(context, center, checking) { work, bytes ->
                if (checking() || work >= funding.availableWork || !funding.reserveAllocation(bytes)) false
                else {
                    budget.observe(preparation = work)
                    !checking()
                }
            }
            if (graph.captured && !checking()) capacityBranchSupports = graph
            countCapacity("BranchPreparation", funding.spent - before)
        }
        if (capacityBranchSupports?.connectsOppositeCapacity(coordinate.id) != true) return null
        capacityBranchPreferredSeed = seed
        consumeImport(seed)
        return upper
    }

    private fun advanceCapacity(): Boolean {
        val originalCheck = incumbentCompletionCheck ?: return false
        if (completion == null) return false
        val checking = stop or ExecutionControl { paused() }
        val seed = importedIncumbent
        val cutoff = value
        val before = funding.spent
        if (seed != null && seed === incumbent && seed !== capacitySeed && cutoff != null && capacityAttempts < 2) {
            capacityExchange?.close()
            capacitySeed = seed
            capacityAttempts++
            capacityExchange = LinearCapacityExchange.start(context, seed, cutoff, budget, originalCheck, checking,
                gap?.floor(cutoff) ?: cutoff, groupSettings = params.takeIf { groupedCapacityExchanges })
            if (capacityExchange != null) {
                countCapacity("Offers", 1L)
                consumeImport(seed)
            }
        }
        val exchange = capacityExchange
        val previousHits = exchange?.refutationHits ?: 0
        val sample = exchange?.advance(checking)
        if (funding.spent > before) countCapacity("Work", funding.spent - before)
        val hits = (exchange?.refutationHits ?: 0) - previousHits
        if (hits > 0) countCapacity("RefutationsReused", hits.toLong())
        if (exchange?.unsupportedCenter == true) countCapacity("UnsuitableCenters", 1L)
        if (sample != null) {
            countCapacity("OriginalChecked", 1L)
            offer(sample)
            if (incumbent === sample) countCapacity("Accepted", 1L)
        }
        if (exchange?.finished == true) capacityExchange = null
        return paused() && !stop() && !funding.exhausted
    }

    private fun countCapacity(stage: String, units: Long) {
        val key = "numericalCapacity$stage"
        externalOffers[key] = (externalOffers[key] ?: 0L) + units
    }

    private fun observeExternalOffer(external: Boolean, stage: String) {
        if (external && observeExternalIncumbents) {
            val key = "numericalExternal$stage"
            externalOffers[key] = (externalOffers[key] ?: 0L) + 1L
        }
    }

    private fun offer(sample: Sample, external: Boolean) {
        val checking = if (external) completion?.checking(stop) ?: stop else stop
        if (checking()) {
            observeExternalOffer(external, "Stopped")
            return
        }
        if (sample.exactReals == null && context.objective.keys.any {
                it.kind == com.eignex.klause.solver.evidence.SourceCoordinate.Kind.Real
            }
        ) {
            observeExternalOffer(external, "MissingExactReals")
            return
        }
        val checked = SourceEvidenceVerifier(context.withLinearAuthority()).verify(SourceEvidence(context.scope,
            SourceClaim.Witness(sample), SourceDerivation.SourceWitness), checking)
        if (checked != SourceEvidenceCheck.Checked) {
            observeExternalOffer(external, if (checked is SourceEvidenceCheck.Rejected) "PointRejected"
            else "PointUnavailable")
            return
        }
        val exact = context.linearValue(sample, checking)
        if (exact == null) {
            observeExternalOffer(external, "ObjectiveUnavailable")
            return
        }
        val standing = value
        val minimizes = context.scope.objective?.sense == ObjectiveSense.MINIMIZE
        if (standing != null && if (minimizes) exact >= standing else exact <= standing) {
            observeExternalOffer(external, "NotImproving")
            return
        }
        incumbent = sample
        importedIncumbent = null
        value = exact
        incumbentRevision++
        observeExternalOffer(external, "Accepted")
        callback(sample, exact)
    }

    val objectiveBound: SourceEvidence? get() = component.rootBound

    fun snapshot(reason: TerminationReason): LinearInvocationResult = result
        ?: LinearInvocationResult(null, component.rootBound, incumbent, value, reason, stats)

    private fun finish(terminal: SourceEvidence?, reason: TerminationReason,
        gapClosed: Boolean = false): LinearInvocationResult {
        val cancelled = stop()
        val accepted = terminal?.takeUnless { cancelled }
        val stopped = if (cancelled) {
            if (params.timeout()) TerminationReason.Timeout else TerminationReason.Cancelled
        } else reason
        result = LinearInvocationResult(accepted, component.rootBound, incumbent, value, stopped, stats,
            gapClosed && !cancelled)
        return requireNotNull(result)
    }

    override fun close() {
        if (closed) return
        closed = true
        state.capture(session)
        try {
            session.popTo(0)
        } finally {
            try {
                component.close()
            } finally {
                try {
                    capacityExchange?.close()
                } finally {
                    completion?.close()
                    callback = { _, _ -> }
                }
            }
        }
    }
}
