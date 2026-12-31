package com.eignex.klause.backtrack

import com.eignex.klause.backtrack.selector.IndomainMin
import com.eignex.klause.backtrack.selector.InputOrder
import com.eignex.klause.backtrack.selector.configKey
import com.eignex.klause.count.ApproxCountConfig
import com.eignex.klause.count.Count
import com.eignex.klause.count.CountConfig
import com.eignex.klause.count.ExactCountConfig
import com.eignex.klause.count.SamplingConfig
import com.eignex.klause.count.accurateSamples
import com.eignex.klause.count.scopedApproximateCount
import com.eignex.klause.count.scopedCount
import com.eignex.klause.count.scopedExactCount
import com.eignex.klause.engine.StatelessSession
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.baked
import com.eignex.klause.result.SolveResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.result.withSourceSemantics
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solution.Sample
import com.eignex.klause.stats.SolveStatsSink
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.MutableExecutionControl
import com.eignex.klause.util.runAll
import com.eignex.klause.util.suppressing

/**
 * A scoped backtracking session retaining root-valid learned clauses, branching activities, and LP
 * basis state across assumption queries ([push], [pop], [solve], and [satisfyUnderAssumptions]).
 *
 * The backing [problem] remains immutable; only consequences valid without retracted assumptions
 * survive across queries. Changing structural search parameters rebuilds the retained traversal,
 * and [reset] discards it explicitly. Single-threaded: an open stream or resumable handle excludes
 * other operations, scope changes, and [reset] until closed.
 */
class BacktrackSession(override val solver: BacktrackSolver) : StatelessSession<BacktrackParams>(solver) {
    private var retained: RetainedSearch? = null

    /** Discard retained learned clauses, branching activities, and LP basis state; requires an idle session. */
    fun reset() {
        ensureAvailable()
        releaseRetained()
    }

    /** Release the active owner and retained search state; idempotent. */
    override fun close() = runAll({ super.close() }, { releaseRetained() })

    override fun solve(params: BacktrackParams): SolveResult = super.solve(params)

    internal override fun approximateCountScoped(assumptions: Assumptions, config: ApproxCountConfig): Count =
        solver.problem.scopedApproximateCount(assumptions, config, solver.relaxation)

    internal override fun exactCountScoped(assumptions: Assumptions, config: ExactCountConfig): Sequence<Count> =
        solver.problem.scopedExactCount(assumptions, config, solver.relaxation)

    internal override fun countScoped(assumptions: Assumptions, config: CountConfig): Count =
        solver.problem.scopedCount(assumptions, config, solver.relaxation)

    internal override fun accurateSamplesScoped(assumptions: Assumptions, config: SamplingConfig): Sequence<Sample> =
        solver.problem.accurateSamples(assumptions, config, solver.relaxation)

    internal override val isRootUnsat: Boolean
        get() = solver.problem.baked is PropagationResult.Unsat || retained?.traversal?.isBaseRootUnsat == true

    @Suppress("TooGenericExceptionCaught") // any search failure discards retained state so later calls start clean
    internal override fun solveScoped(params: BacktrackParams): SolveResult {
        if (solver.problem.sourceLayout != null || params.componentFactory != null) return solver.solve(params)
        val config = RetainedSearchConfig.of(params)
        val existing = retained
        if (existing != null && existing.config != config) releaseRetained()
        if (retained == null && params.cancellation()) return solver.solve(params)

        val sink = SolveStatsSink(backend = "backtrack").also { it.start() }
        val current = retained ?: try {
            openRetained(params, config, sink).also { retained = it }
        } catch (failure: Throwable) {
            releaseRetained(failure)
            throw failure
        }
        return runRetainedQuery(current, params, sink)
    }

    @Suppress("TooGenericExceptionCaught")
    private fun runRetainedQuery(
        current: RetainedSearch,
        params: BacktrackParams,
        sink: SolveStatsSink,
    ): SolveResult = try {
        current.cancellation.delegate = params.cancellation
        if (current.traversal.initializationCancelled) {
            abortedPreparation(sink, params.cancellation)
        } else {
            current.traversal.rebind(params.assumptions, params, sink)
            if (current.traversal.preparationPending || current.traversal.initializationCancelled) {
                abortedPreparation(sink, params.cancellation)
            } else {
                val outcome = checkNotNull(current.traversal.next()) { "an unsliced traversal never pauses" }
                solver.verdictOf(outcome, params.assumptions, sink)
            }
        }
    } catch (failure: Throwable) {
        releaseRetained(failure)
        throw failure
    }

    private fun abortedPreparation(sink: SolveStatsSink, cancellation: ExecutionControl): SolveResult {
        releaseRetained()
        sink.timedOut = true
        sink.stop()
        val reason = if (cancellation.deadline()?.hasPassedNow() == true) {
            TerminationReason.Timeout
        } else {
            TerminationReason.Cancelled
        }
        return SolveResult.Unknown(reason, sink.snapshot()).withSourceSemantics(solver.problem.semantics)
    }

    private fun openRetained(
        params: BacktrackParams,
        config: RetainedSearchConfig,
        sink: SolveStatsSink,
    ): RetainedSearch {
        val liveCancellation = MutableExecutionControl(params.cancellation)
        val rootParams = params.copy(
            assumptions = Assumptions.None,
            cancellation = liveCancellation,
        )
        val traversal = CpSatisfactionTraversal(
            solver.problem,
            rootParams,
            sink,
            solver.relaxation,
            propagationCancellation = liveCancellation,
            projection = solver.propagationProjection(params.nativeSat ?: true),
            singleModel = true,
            rebindable = true,
            tuning = solver.tuning,
        )
        return RetainedSearch(config, liveCancellation, traversal)
    }

    private fun releaseRetained(primary: Throwable? = null) {
        val current = retained ?: return
        retained = null
        primary.suppressing { current.traversal.close() }
    }
}

private class RetainedSearch(
    val config: RetainedSearchConfig,
    val cancellation: MutableExecutionControl,
    val traversal: CpSatisfactionTraversal,
)

// The parameters that decide whether a retained search may serve a query. A change in any parameter that is not
// reset below discards the retained search, so every parameter a query may vary freely is reset.
private data class RetainedSearchConfig(
    val variableSelectorKey: Any,
    val valueSelectorKey: Any,
    val shared: BacktrackParams,
) {
    companion object {
        fun of(params: BacktrackParams): RetainedSearchConfig = RetainedSearchConfig(
            variableSelectorKey = params.variableSelector.configKey(),
            valueSelectorKey = params.valueSelector.configKey(),
            shared = params.copy(
                variableSelector = InputOrder,
                valueSelector = IndomainMin,
                componentFactory = null,
                assumptions = Assumptions.None,
                cancellation = ExecutionControl.Never,
                maxDecisions = Long.MAX_VALUE,
                maxInstructions = null,
                nodeBudget = null,
                minHammingDistance = 0,
                recentWindow = 0,
                objectiveBoundSupplier = null,
                objectiveLowerBoundSink = null,
                objectiveLowerBoundSupplier = null,
                sharedIncumbents = null,
                improvedSolutionSink = null,
                globalVarBoundSink = null,
                globalVarLowerSupplier = null,
                globalVarUpperSupplier = null,
                globalVarImportSink = null,
                sharingTimer = null,
                optimalityGap = null,
                objectiveGuidedValues = false,
                onEvent = null,
                branchObserver = null,
            ),
        )
    }
}
