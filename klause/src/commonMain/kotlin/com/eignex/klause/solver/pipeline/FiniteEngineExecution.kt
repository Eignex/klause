package com.eignex.klause.solver.pipeline

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackRecipe
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.backtrack.NodeBudget
import com.eignex.klause.backtrack.PooledGuidanceObservation
import com.eignex.klause.backtrack.SearchOutcome
import com.eignex.klause.backtrack.toBacktrackParams
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.scheduling.Cumulative
import com.eignex.klause.factor.scheduling.Diffn
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.SearchHints
import com.eignex.klause.localsearch.DefinitionalSweep
import com.eignex.klause.localsearch.LeafRealCompletion
import com.eignex.klause.localsearch.LocalSearchSolver
import com.eignex.klause.localsearch.PreparedWeightedClauseObjective
import com.eignex.klause.localsearch.WeightedClauseOccurrences
import com.eignex.klause.localsearch.strategy.LocalSearchRecipe
import com.eignex.klause.lp.bounding.LpConfig
import com.eignex.klause.lp.bounding.LpRootPointObservation
import com.eignex.klause.lp.engine.LpQueryObservation
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.lp.engine.LpZeroObjectivePricing
import com.eignex.klause.portfolio.ArmFault
import com.eignex.klause.portfolio.AttributedImprovement
import com.eignex.klause.portfolio.BacktrackCatalog
import com.eignex.klause.portfolio.EngineMix
import com.eignex.klause.portfolio.Kind
import com.eignex.klause.portfolio.LocalSearchCatalog
import com.eignex.klause.portfolio.PortfolioScenario
import com.eignex.klause.portfolio.capLp
import com.eignex.klause.portfolio.editing
import com.eignex.klause.presolve.SourceMapping
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.solver.ProblemClass
import com.eignex.klause.solver.ProblemProfile
import com.eignex.klause.solver.ResumableSearch
import com.eignex.klause.solver.ResumableSolve
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.SolveResult
import com.eignex.klause.solver.objective.IncrementalObjective
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.objective.Objective
import com.eignex.klause.solver.objective.ObjectiveScore
import com.eignex.klause.solver.objective.ObjectiveScorer
import com.eignex.klause.solver.objective.OptimalityGap
import com.eignex.klause.solver.objective.WeightedClauseObjective
import com.eignex.klause.solver.result.MinimizeResult
import com.eignex.klause.solver.result.SearchEvent
import com.eignex.klause.solver.result.SolveStats
import com.eignex.klause.solver.result.TerminationReason
import com.eignex.klause.solver.result.terminationReason
import com.eignex.klause.solver.validation.FiniteSourceAcceptance
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.includingStop
import com.eignex.util.numbers.BigFraction
import kotlin.time.Duration
import kotlin.time.TimeMark
import kotlin.time.TimeSource

internal class FiniteExecutionRequest(
    val problem: BakedProblem,
    val preparedPlan: PreparedSourcePlan,
    val engine: FiniteEngine,
    val optimize: Boolean,
    val objective: LinearObjective?,
    val localSearchObjective: IncrementalObjective?,
    val definitionalSweep: DefinitionalSweep?,
    val searchHints: SearchHints?,
    // Ignored by the fixed route.
    val cores: Int,
    val executionOptions: ExecutionOptions,
    val randomSeed: Long?,
    val defaultArms: Int,
    val lpConfig: LpConfig,
    val zeroObjectivePricing: LpZeroObjectivePricing,
    val cancellation: ExecutionControl,
    val nodeBudget: NodeBudget?,
    // Advisory, supplied to fixed-backtrack LP components.
    val solveBudgetMillis: Long?,
    val allSolutions: Boolean,
    val solutionCap: Long?,
    // True after the frontend's shared wall-clock deadline has elapsed.
    val deadlineExceeded: () -> Boolean,
    val onEvent: ((SearchEvent) -> Unit)?,
    val onPortfolioEvent: ((worker: String, event: SearchEvent) -> Unit)?,
    // Told about each portfolio arm quarantined for a result the model refutes.
    val onPortfolioFault: ((ArmFault) -> Unit)? = null,
    val lpSolveContext: LpSolveContext,
    val toleranceCheck: ((Sample) -> Boolean)? = null,
    val sourceInvocation: PreparedSourceInvocation? = null,
    val sourceMapping: SourceMapping? = null,
    val sourceControls: SourceFiniteControls? = null,
    val numericalCompanionParams: TheoryParams? = null,
    val numericalRepairCheck: ((Sample, ExecutionControl) -> Boolean)? = null,
    val onPortfolioLpQuery: ((String, Double?, LpQueryObservation) -> Unit)? = null,
    val onPortfolioGuidance: ((String, PooledGuidanceObservation) -> Unit)? = null,
    val onPortfolioJointRepair: ((String, Long, JointRepairObservation) -> Unit)? = null,
    val onPortfolioSession: ((String, PropagationSession) -> Unit)? = null,
    val onPortfolioRootPoint: ((String, LpRootPointObservation) -> Unit)? = null,
    val optimalityGap: OptimalityGap? = null,
    // A caller's score over [problem], minimized in place of [objective].
    val scorer: ObjectiveScorer? = null,
)

internal class FiniteExecutionCallbacks(
    val onSample: (Sample) -> Unit,
    val onImprovement: (FiniteImprovement) -> Unit,
)

internal class FiniteImprovement(
    val sample: Sample,
    val workerLabel: String,
    // Since portfolio minimization began.
    val elapsedMs: Long,
    // Engine-normalized.
    val objective: Double,
)

internal sealed class FiniteExecutionResult {
    class Completed(
        val verdict: FiniteExecutionVerdict,
        val stats: SolveStats,
        val solutions: Long,
        val bestSample: Sample?,
        // Excludes route planning and worker construction.
        val elapsedMs: Long,
        // On `FiniteExecutionVerdict.UNBOUNDED`, the recession ray of the reals through `bestSample`.
        val unboundedDirection: List<BigFraction>? = null,
        val nativeSourceResult: SolveResult? = null,
        val nativeSourceMinimum: MinimizeResult? = null,
        val terminationReason: TerminationReason? = null,
        // On `FiniteExecutionVerdict.OPTIMAL` within the optimality gap, the proved working objective bound.
        val gapBound: Double? = null,
    ) : FiniteExecutionResult() {
        var completeSearchAdmitted: Boolean? = null
        var nativeObjectiveBound: FiniteObjectiveBound? = null
        var componentBound: BigFraction? = null

        // The engine's value of `bestSample`.
        var bestScore: ObjectiveScore? = null
    }

    class DryRun(
        val heading: String,
        val lines: List<String>,
    ) : FiniteExecutionResult()
}

internal enum class FiniteExecutionVerdict {
    SAT,

    UNSAT,

    UNKNOWN,

    OPTIMAL,

    BEST_FOUND,

    UNBOUNDED,
}

internal class ResumableBlockSearch(
    val handle: ResumableSearch,
    val workerLabel: String,
    val completeSearchAdmitted: Boolean,
    private val statsProvider: () -> SolveStats,
    private val nativeBoundProvider: () -> FiniteObjectiveBound?,
    private val closeOwner: () -> Unit,
    val boundsDecisionsDirectly: Boolean = false,
) : AutoCloseable {
    private var closed = false
    private var cachedStats: SolveStats? = null
    private var cachedNativeBound: FiniteObjectiveBound? = null

    val stats: SolveStats get() = cachedStats ?: statsProvider()
    val nativeObjectiveBound: FiniteObjectiveBound?
        get() = if (closed) cachedNativeBound else nativeBoundProvider()

    @Suppress("TooGenericExceptionCaught")
    override fun close() {
        if (closed) return
        closed = true
        var failure: Throwable? = null
        try {
            cachedNativeBound = nativeBoundProvider()
        } catch (caught: Throwable) {
            failure = caught
        }
        try {
            handle.close()
        } catch (caught: Throwable) {
            if (failure == null) failure = caught else failure.addSuppressed(caught)
        }
        try {
            cachedStats = statsProvider()
        } catch (caught: Throwable) {
            if (failure == null) failure = caught else failure.addSuppressed(caught)
        }
        try {
            closeOwner()
        } catch (caught: Throwable) {
            if (failure == null) failure = caught else failure.addSuppressed(caught)
        }
        failure?.let { throw it }
    }
}

internal class ResumableBlockSolve(
    val handle: ResumableSolve,
    val completeSearchAdmitted: Boolean,
    private val statsProvider: () -> SolveStats,
    private val closeOwner: () -> Unit,
) : AutoCloseable {
    private var closed = false
    private var cachedStats: SolveStats? = null

    val stats: SolveStats get() = cachedStats ?: statsProvider()

    @Suppress("TooGenericExceptionCaught")
    override fun close() {
        if (closed) return
        closed = true
        var failure: Throwable? = null
        try {
            handle.close()
        } catch (caught: Throwable) {
            failure = caught
        }
        try {
            cachedStats = statsProvider()
        } catch (caught: Throwable) {
            if (failure == null) failure = caught else failure.addSuppressed(caught)
        }
        try {
            closeOwner()
        } catch (caught: Throwable) {
            if (failure == null) failure = caught else failure.addSuppressed(caught)
        }
        failure?.let { throw it }
    }
}

@Suppress("TooGenericExceptionCaught") // construction failure closes the allocated portfolio executor
internal fun FinitePipeline.openResumableOptimize(request: FiniteExecutionRequest): ResumableBlockSearch? {
    if (!request.optimize || request.objective == null || request.sourceControls != null ||
        request.preparedPlan.weightedClauses != null
    ) return null
    return when (request.engine) {
        FiniteEngine.FIXED -> {
            val options = if (request.problem.fixedCumulativeScheduling()) {
                ExecutionOptions(ExecutionOption.costAwarePropagation(true)).overriddenBy(request.executionOptions)
            } else request.executionOptions
            val plan = planFixedBacktrack(
                FixedBacktrackPlanRequest(
                    annotatedParams = request.fixedAnnotation(),
                    executionOptions = options,
                    randomSeed = request.randomSeed,
                    cancellation = request.cancellation,
                    nodeBudget = request.nodeBudget,
                    solveBudgetMillis = request.solveBudgetMillis,
                    lpConfig = request.lpConfig,
                    zeroObjectivePricing = request.zeroObjectivePricing,
                    onEvent = request.onEvent,
                ),
            )
            if (plan.dryRun) return null
            val params = plan.params.copy(
                toleranceCheck = request.toleranceCheck,
                optimalityGap = request.optimalityGap,
            )
            val handle = BacktrackSolver(request.problem, request.lpSolveContext).resumable(request.objective, params)
            ResumableBlockSearch(
                handle = handle,
                workerLabel = "fixed",
                completeSearchAdmitted = true,
                statsProvider = { handle.stats },
                nativeBoundProvider = { null },
                closeOwner = {},
            )
        }

        FiniteEngine.BACKTRACK, FiniteEngine.LOCAL_SEARCH, FiniteEngine.MIXED, FiniteEngine.ALNS -> {
            val prepared = preparePortfolioExecution(request) as? PreparedPortfolioExecution.Ready ?: return null
            val executor = prepared.executor
            try {
                executor.openResumableBlockSearch(request.cancellation)
            } catch (failure: Throwable) {
                runCatching { executor.close() }.exceptionOrNull()?.let(failure::addSuppressed)
                throw failure
            }
        }
    }
}

@Suppress("TooGenericExceptionCaught") // construction failure closes the allocated portfolio executor
internal fun FinitePipeline.openResumableSolve(request: FiniteExecutionRequest): ResumableBlockSolve? {
    if (request.optimize || request.sourceControls != null || request.preparedPlan.weightedClauses != null ||
        request.allSolutions || (request.solutionCap ?: 1L) > 1L
    ) return null
    return when (request.engine) {
        FiniteEngine.FIXED -> {
            val plan = planFixedBacktrack(
                FixedBacktrackPlanRequest(
                    annotatedParams = request.fixedAnnotation(),
                    executionOptions = request.executionOptions,
                    randomSeed = request.randomSeed,
                    cancellation = request.cancellation,
                    nodeBudget = request.nodeBudget,
                    solveBudgetMillis = request.solveBudgetMillis,
                    lpConfig = request.lpConfig,
                    zeroObjectivePricing = request.zeroObjectivePricing,
                    onEvent = request.onEvent,
                ),
            )
            if (plan.dryRun) return null
            val params = plan.params.copy(toleranceCheck = request.toleranceCheck)
            val handle = BacktrackSolver(request.problem, request.lpSolveContext).resumableSolve(params)
            ResumableBlockSolve(
                handle = handle,
                completeSearchAdmitted = true,
                statsProvider = { handle.stats },
                closeOwner = {},
            )
        }

        FiniteEngine.BACKTRACK, FiniteEngine.LOCAL_SEARCH, FiniteEngine.MIXED, FiniteEngine.ALNS -> {
            val prepared = preparePortfolioExecution(request) as? PreparedPortfolioExecution.Ready ?: return null
            val executor = prepared.executor
            try {
                val handle = executor.openSolve(request.cancellation)
                ResumableBlockSolve(
                    handle = handle,
                    completeSearchAdmitted = executor.completeSearchAdmitted,
                    statsProvider = { handle.stats },
                    closeOwner = executor::close,
                )
            } catch (failure: Throwable) {
                runCatching { executor.close() }.exceptionOrNull()?.let(failure::addSuppressed)
                throw failure
            }
        }
    }
}

internal fun FinitePipeline.execute(
    request: FiniteExecutionRequest,
    callbacks: FiniteExecutionCallbacks,
): FiniteExecutionResult = if (request.sourceControls != null) {
    executeSourceFinite(request, callbacks).withCompleteSearch(request.sourceControls is SourceFiniteControls.Backtrack)
} else when (request.engine) {
    FiniteEngine.FIXED -> executeFixed(request, callbacks).withCompleteSearch(true)

    FiniteEngine.BACKTRACK, FiniteEngine.LOCAL_SEARCH, FiniteEngine.MIXED, FiniteEngine.ALNS ->
        executePortfolio(request, callbacks)
}

private fun FiniteExecutionResult.withCompleteSearch(value: Boolean): FiniteExecutionResult {
    if (this is FiniteExecutionResult.Completed) completeSearchAdmitted = value
    return this
}

private fun executeSourceFinite(
    request: FiniteExecutionRequest,
    callbacks: FiniteExecutionCallbacks,
): FiniteExecutionResult {
    require(request.sourceInvocation != null)
    if (request.optimize) return executeSourceMinimum(request, callbacks)
    val start = TimeSource.Monotonic.markNow()
    if (request.allSolutions || (request.solutionCap ?: 1L) > 1L) {
        val controls = request.sourceControls as? SourceFiniteControls.Backtrack
            ?: pipelineConfigError("source enumeration requires backtrack controls")
        return executeFixedSatisfy(BacktrackSolver(request.problem, request.lpSolveContext),
            controls.params.copy(cancellation = controls.cancellation.includingStop(request.cancellation),
                toleranceCheck = request.toleranceCheck), request, callbacks, start)
    }
    val solved = when (val controls = requireNotNull(request.sourceControls)) {
        is SourceFiniteControls.Backtrack -> BacktrackSolver(request.problem, request.lpSolveContext).solve(
            controls.params.copy(cancellation = controls.cancellation.includingStop( request.cancellation),
                toleranceCheck = request.toleranceCheck,
            )
        )
        is SourceFiniteControls.LocalSearch -> {
            val completion = if (request.problem.numRealVars > 0) {
                LeafRealCompletion(
                    request.problem, null, request.toleranceCheck,
                    numericalLp = request.lpSolveContext.numericalDeductions,
                )
            } else null
            try {
                LocalSearchSolver(request.problem, completion = completion).solve(
                    controls.params.copy(cancellation = controls.cancellation.includingStop(request.cancellation)),
                )
            } finally {
                completion?.close()
            }
        }
    }
    val sample = (solved as? SolveResult.Sat)?.assignment
    if (sample != null) callbacks.onSample(sample)
    return FiniteExecutionResult.Completed(
        when (solved) {
            is SolveResult.Sat -> FiniteExecutionVerdict.SAT
            is SolveResult.Unsat -> FiniteExecutionVerdict.UNSAT
            is SolveResult.Unknown -> FiniteExecutionVerdict.UNKNOWN
        },
        solved.stats,
        if (sample == null) 0L else 1L,
        sample,
        start.elapsedNow().inWholeMilliseconds,
        nativeSourceResult = solved,
        terminationReason = (solved as? SolveResult.Unknown)?.reason,
    )
}

private fun executeSourceMinimum(
    request: FiniteExecutionRequest,
    callbacks: FiniteExecutionCallbacks,
): FiniteExecutionResult {
    val start = TimeSource.Monotonic.markNow()
    val controls = requireNotNull(request.sourceControls)
    val weighted = request.preparedPlan.weightedClauses?.let(::WeightedClauseObjective)
    val result = if (weighted == null) executeSourceLinearMinimum(request, controls)
    else executeSourceWeightedMinimum(request, controls, weighted)
    val sample = result.assignment
    if (sample != null) callbacks.onSample(sample)
    return FiniteExecutionResult.Completed(
        when (result) {
            is MinimizeResult.Optimal -> FiniteExecutionVerdict.OPTIMAL
            is MinimizeResult.BestFound -> FiniteExecutionVerdict.BEST_FOUND
            is MinimizeResult.Unbounded -> FiniteExecutionVerdict.UNBOUNDED
            is MinimizeResult.Infeasible -> FiniteExecutionVerdict.UNSAT
            is MinimizeResult.Unknown -> FiniteExecutionVerdict.UNKNOWN
        },
        result.stats,
        if (sample == null) 0L else 1L,
        sample,
        start.elapsedNow().inWholeMilliseconds,
        (result as? MinimizeResult.Unbounded)?.direction,
        nativeSourceMinimum = result,
        gapBound = (result as? MinimizeResult.Optimal)?.gapBound,
        terminationReason = result.incompleteReason(),
    )
}

private fun executeSourceLinearMinimum(
    request: FiniteExecutionRequest,
    controls: SourceFiniteControls,
): MinimizeResult {
    val objective = requireNotNull(request.objective)
    return when (controls) {
        is SourceFiniteControls.Backtrack -> BacktrackSolver(request.problem, request.lpSolveContext).minimize(
            objective, controls.params.copy(cancellation = controls.cancellation.includingStop( request.cancellation),
                toleranceCheck = request.toleranceCheck, optimalityGap = request.optimalityGap,
            )
        )
        is SourceFiniteControls.LocalSearch -> {
            val completion = if (request.problem.numRealVars > 0) {
                LeafRealCompletion(
                    request.problem, objective, request.toleranceCheck,
                    numericalLp = request.lpSolveContext.numericalDeductions,
                )
            } else null
            try {
                LocalSearchSolver(request.problem, completion = completion).minimize(
                    objective,
                    controls.params.copy(cancellation = controls.cancellation.includingStop(request.cancellation)),
                )
            } finally {
                completion?.close()
            }
        }
    }
}

private fun executeSourceWeightedMinimum(
    request: FiniteExecutionRequest,
    controls: SourceFiniteControls,
    objective: WeightedClauseObjective,
): MinimizeResult {
    val stop = controls.cancellation.includingStop(request.cancellation)
    return when (controls) {
        is SourceFiniteControls.Backtrack -> {
            val relaxation = WeightedClauseRelaxation.prepare(request.problem, objective, stop)
                ?: return MinimizeResult.Unknown(TerminationReason.Cancelled)
            val params = controls.params.copy(
                cancellation = stop,
                toleranceCheck = request.toleranceCheck?.let { check ->
                    { sample -> relaxation.sourceSample(sample, stop)?.let(check) == true }
                },
                optimalityGap = request.optimalityGap,
            )
            val solver = BacktrackSolver(relaxation.problem, request.lpSolveContext)
            solver.openImprovements(relaxation.objective, params).use { relaxation.sourceMinimum(it, stop) }
        }

        is SourceFiniteControls.LocalSearch -> {
            val occurrences = WeightedClauseOccurrences.prepare(objective.source, stop)
                ?: return MinimizeResult.Unknown(TerminationReason.Cancelled)
            val solver = LocalSearchSolver(request.problem)
            val preparedObjective = PreparedWeightedClauseObjective(objective, occurrences)
            solver.engine.improvements(preparedObjective, controls.params.copy(cancellation = stop)).last()
        }
    }
}

// This route promises the annotation's own value order, so it drops the guidance other engines may add.
private fun FiniteExecutionRequest.fixedAnnotation(): BacktrackParams? =
    searchHints?.copy(solutionGuided = false)?.toBacktrackParams(problem.numBoolVars, problem.numIntVars)

private fun executeFixed(request: FiniteExecutionRequest, callbacks: FiniteExecutionCallbacks): FiniteExecutionResult {
    val weighted = request.preparedPlan.weightedClauses?.let(::WeightedClauseObjective)
    val relaxation = weighted?.let {
        WeightedClauseRelaxation.prepare(request.problem, it, request.cancellation)
            ?: return FiniteExecutionResult.Completed(
                FiniteExecutionVerdict.UNKNOWN, SolveStats.EMPTY, 0, null, 0,
                terminationReason = TerminationReason.Cancelled,
            )
    }
    val options = if (request.optimize && request.problem.fixedCumulativeScheduling()) {
        ExecutionOptions(ExecutionOption.costAwarePropagation(true)).overriddenBy(request.executionOptions)
    } else request.executionOptions
    val plan = FinitePipeline.planFixedBacktrack(
        FixedBacktrackPlanRequest(
            annotatedParams = request.fixedAnnotation(),
            executionOptions = options,
            randomSeed = request.randomSeed,
            cancellation = request.cancellation,
            nodeBudget = request.nodeBudget,
            solveBudgetMillis = request.solveBudgetMillis,
            lpConfig = request.lpConfig,
            zeroObjectivePricing = request.zeroObjectivePricing,
            onEvent = request.onEvent,
        ),
    )
    val solver = BacktrackSolver(relaxation?.problem ?: request.problem, request.lpSolveContext)
    if (plan.dryRun) return FiniteExecutionResult.DryRun("solver dry-run:", solver.describe(plan.params).lines())

    val tolerance = request.toleranceCheck
    val params = plan.params.copy(
        toleranceCheck = if (relaxation == null || tolerance == null) tolerance
        else { sample -> relaxation.sourceSample(sample, plan.params.cancellation)?.let(tolerance) == true },
        optimalityGap = request.optimalityGap,
    )
    val start = TimeSource.Monotonic.markNow()
    return when {
        relaxation != null -> {
            var solutions = 0L
            val result = solver.openImprovements(relaxation.objective, params).use { stream ->
                relaxation.sourceMinimum(stream, params.cancellation) { sample ->
                    solutions++
                    callbacks.onSample(sample)
                }
            }
            executePortfolioOptimize(result, solutions, callbacks, start)
        }

        request.optimize -> executeFixedOptimize(
            solver, params, requireNotNull(request.scorer ?: request.objective), callbacks, start,
        )

        else -> executeFixedSatisfy(solver, params, request, callbacks, start)
    }
}

private fun Problem.fixedCumulativeScheduling(): Boolean {
    if (numRealVars != 0) return false
    var found = false
    for (factor in factors) {
        if (factor is Diffn) return false
        if (factor !is Cumulative) continue
        if (factor.presents.isNotEmpty() || factor.durationVars.isNotEmpty() ||
            factor.resourceVars.isNotEmpty() || factor.capacityVar >= 0
        ) return false
        found = true
    }
    return found
}

private fun executeFixedSatisfy(
    solver: BacktrackSolver,
    params: BacktrackParams,
    request: FiniteExecutionRequest,
    callbacks: FiniteExecutionCallbacks,
    start: TimeMark,
): FiniteExecutionResult.Completed {
    val enumerating = request.allSolutions || (request.solutionCap ?: 1L) > 1L
    val limit = if (enumerating) request.solutionCap ?: Long.MAX_VALUE else 1L
    if (!enumerating) {
        val result = solver.solve(params)
        val verdict = when (result) {
            is SolveResult.Sat -> {
                callbacks.onSample(result.assignment)
                FiniteExecutionVerdict.SAT
            }

            is SolveResult.Unsat -> FiniteExecutionVerdict.UNSAT

            is SolveResult.Unknown -> FiniteExecutionVerdict.UNKNOWN
        }
        return FiniteExecutionResult.Completed(
            verdict = verdict,
            stats = result.stats,
            solutions = if (result is SolveResult.Sat) 1 else 0,
            bestSample = null,
            elapsedMs = start.elapsedNow().inWholeMilliseconds,
            terminationReason = (result as? SolveResult.Unknown)?.reason,
        )
    }

    var solutions = 0L
    var timedOut = false
    var indeterminate = false
    var exhausted = false
    var reason: TerminationReason? = null
    solver.enumerationOutcomes(params).use { outcomes ->
        for (outcome in outcomes) {
            when (outcome) {
                is SearchOutcome.Found -> {
                    if (request.deadlineExceeded()) {
                        timedOut = true
                        reason = TerminationReason.Timeout
                        break
                    }
                    callbacks.onSample(outcome.sample)
                    solutions++
                    if (solutions >= limit) break
                }

                is SearchOutcome.Exhausted -> {
                    indeterminate = outcome.indeterminate
                    exhausted = !indeterminate
                    if (indeterminate) reason = outcome.stopCause.terminationReason()
                    break
                }

                is SearchOutcome.BudgetCapped -> {
                    timedOut = true
                    reason = outcome.stopCause?.terminationReason() ?: when {
                        request.deadlineExceeded() -> TerminationReason.Timeout
                        request.nodeBudget?.exhausted() == true -> TerminationReason.BudgetExhausted
                        request.cancellation() -> TerminationReason.Cancelled
                        else -> TerminationReason.BudgetExhausted
                    }
                    break
                }
            }
        }
    }
    val verdict = when {
        (timedOut || indeterminate) && solutions == 0L -> FiniteExecutionVerdict.UNKNOWN
        solutions == 0L -> FiniteExecutionVerdict.UNSAT
        exhausted -> FiniteExecutionVerdict.SAT
        else -> FiniteExecutionVerdict.BEST_FOUND
    }
    return FiniteExecutionResult.Completed(
        verdict = verdict,
        stats = SolveStats.EMPTY,
        solutions = solutions,
        bestSample = null,
        elapsedMs = start.elapsedNow().inWholeMilliseconds,
        terminationReason = reason,
    )
}

private fun executeFixedOptimize(
    solver: BacktrackSolver,
    params: BacktrackParams,
    objective: Objective,
    callbacks: FiniteExecutionCallbacks,
    start: TimeMark,
): FiniteExecutionResult.Completed {
    var solutions = 0L
    var stats = SolveStats.EMPTY
    var bestSample: Sample? = null
    var bestScore: ObjectiveScore? = null
    var reason: TerminationReason? = null
    for (step in solver.improvements(objective, params)) {
        stats = step.stats
        reason = step.incompleteReason()
        when (step) {
            is MinimizeResult.WithSample -> {
                callbacks.onSample(step.sample)
                bestSample = step.sample
                bestScore = step.score()
                solutions++
                if (step is MinimizeResult.Optimal) {
                    return FiniteExecutionResult.Completed(
                        verdict = FiniteExecutionVerdict.OPTIMAL,
                        stats = step.stats,
                        solutions = solutions,
                        bestSample = step.sample,
                        elapsedMs = start.elapsedNow().inWholeMilliseconds,
                        gapBound = step.gapBound,
                    ).also { it.bestScore = step.score() }
                }
                if (step is MinimizeResult.Unbounded) {
                    return FiniteExecutionResult.Completed(
                        verdict = FiniteExecutionVerdict.UNBOUNDED,
                        stats = step.stats,
                        solutions = solutions,
                        bestSample = step.sample,
                        elapsedMs = start.elapsedNow().inWholeMilliseconds,
                        unboundedDirection = step.direction,
                    )
                }
            }

            is MinimizeResult.Infeasible -> return FiniteExecutionResult.Completed(
                verdict = FiniteExecutionVerdict.UNSAT,
                stats = step.stats,
                solutions = solutions,
                bestSample = null,
                elapsedMs = start.elapsedNow().inWholeMilliseconds,
            )

            is MinimizeResult.Unknown -> return FiniteExecutionResult.Completed(
                verdict = FiniteExecutionVerdict.UNKNOWN,
                stats = step.stats,
                solutions = solutions,
                bestSample = bestSample,
                elapsedMs = start.elapsedNow().inWholeMilliseconds,
                terminationReason = step.reason,
            )
        }
    }
    return FiniteExecutionResult.Completed(
        verdict = if (solutions == 0L) {
            FiniteExecutionVerdict.UNKNOWN
        } else {
            FiniteExecutionVerdict.BEST_FOUND
        },
        stats = stats,
        solutions = solutions,
        bestSample = bestSample,
        elapsedMs = start.elapsedNow().inWholeMilliseconds,
        terminationReason = reason,
    ).also { it.bestScore = bestScore }
}

private sealed class PreparedPortfolioExecution {
    class Immediate(val result: FiniteExecutionResult) : PreparedPortfolioExecution()
    class Enumerate(val scenario: PortfolioScenario) : PreparedPortfolioExecution()
    class Ready(val executor: PortfolioInvocation) : PreparedPortfolioExecution()
}

private fun preparePortfolioExecution(request: FiniteExecutionRequest): PreparedPortfolioExecution {
    val requestedBooleanTasks = request.executionOptions.bound[ExecutionOption.booleanProofTasks]
    val booleanTaskScope = !request.optimize && request.cores == 1 &&
        (request.engine == FiniteEngine.MIXED || request.engine == FiniteEngine.BACKTRACK)
    if (requestedBooleanTasks == true && !booleanTaskScope) {
        pipelineConfigError("boolean-proof-tasks requires single-core finite satisfaction")
    }
    val booleanProofTasks = if (booleanTaskScope) requestedBooleanTasks else false
    val proofShare = request.executionOptions.bound[ExecutionOption.portfolioProofShare]
    if (proofShare != null && (!proofShare.isFinite() || proofShare !in 0.5..1.0)) {
        pipelineConfigError("portfolio-proof-share must be finite and in [0.5, 1]")
    }
    if (proofShare != null && (!request.optimize || request.cores != 1 ||
            request.engine !in setOf(FiniteEngine.MIXED, FiniteEngine.BACKTRACK))) {
        pipelineConfigError("portfolio proof coverage requires curated single-core finite optimization")
    }
    val plan = FinitePipeline.planPortfolio(
        PortfolioPlanRequest(
            engine = request.engine,
            optimize = request.optimize,
            cores = request.cores,
            executionOptions = request.executionOptions.without(ExecutionOptionScope.PORTFOLIO_PROOF),
            randomSeed = request.randomSeed,
            defaultArms = request.defaultArms,
            lpCeiling = request.lpConfig,
            zeroObjectivePricing = request.zeroObjectivePricing,
            nodeBudget = request.nodeBudget,
            annotationArm = request.searchHints?.toBacktrackParams(
                request.problem.numBoolVars,
                request.problem.numIntVars,
            ),
            toleranceCheck = request.toleranceCheck,
        ),
    )
    if (proofShare != null && (plan !is PortfolioPlan.Execute || plan.scenario.explicitArms ||
            plan.scenario.btPool != null || plan.scenario.lsPool != null || plan.scenario.btEdit != null)) {
        pipelineConfigError("portfolio proof coverage requires a curated recipe pool")
    }
    when (plan) {
        is PortfolioPlan.LocalSearchDryRun ->
            return PreparedPortfolioExecution.Immediate(localSearchDryRun(plan.pool))

        is PortfolioPlan.BacktrackDryRun ->
            return PreparedPortfolioExecution.Immediate(
                backtrackDryRun(
                    request.problem, request.lpSolveContext, plan.pool, plan.kind, plan.zeroObjectivePricing,
                ),
            )

        is PortfolioPlan.Execute -> Unit
    }
    if (!request.optimize && (request.allSolutions || (request.solutionCap ?: 1L) > 1L)) {
        return PreparedPortfolioExecution.Enumerate(plan.scenario)
    }
    val profile = ProblemProfile.of(request.problem, request.optimize)
    val baseScenario = clausalDefaultScenario(
        plan.scenario.copy(numericalLp = request.lpSolveContext.numericalDeductions,
            optimalityGap = request.optimalityGap),
        profile,
        request.defaultArms,
        explicitArms = request.executionOptions.explicitArms,
    )
    val scenario = weightedCoreDefaultScenario(baseScenario, request.problem, request.objective,
        request.executionOptions, request.cancellation)
    if (scenario !== baseScenario) {
        request.onPortfolioEvent?.invoke("portfolio", SearchEvent.WorkerAdmission("core-guided/weighted-default",
            admitted = true, requirements = "bounded early trial with historical-reason refinement",
            declines = emptyList(), selected = true))
    }
    val executor = FinitePipeline.portfolioExecutor(
        request.problem,
        scenario,
        objective = request.objective,
        lsObjective = request.localSearchObjective,
        definitionalSweep = request.definitionalSweep,
        onEvent = request.onPortfolioEvent,
        onFault = request.onPortfolioFault,
        preparedPlan = request.preparedPlan,
        cancellation = request.cancellation,
        numericalCompletion = request.executionOptions.numericalCompletion,
        onLpQuery = request.onPortfolioLpQuery,
        onGuidance = request.onPortfolioGuidance,
        onJointRepair = request.onPortfolioJointRepair,
        onSession = request.onPortfolioSession,
        onRootPoint = request.onPortfolioRootPoint,
        numericalCompanions = request.numericalCompanionParams?.let {
            FiniteNumericalOptions(it,
                numericalRepairCheck = request.numericalRepairCheck?.let { check ->
                    NumericalRepairValidation(check, (request.toleranceCheck as? FiniteSourceAcceptance)
                        ?.leafToleranceModel)
                })
        },
        sourceHints = request.sourceInvocation?.let { invocation ->
            { strategies ->
                invocation.heuristicHints(
                    request.problem,
                    request.objective,
                    request.sourceMapping,
                    request.cancellation,
                    strategies,
                    request.preparedPlan.capabilities,
                    clausesOnly = profile.problemClass == ProblemClass.Sat,
                )
            }
        },
        improvementProofShare = proofShare ?: 0.5,
        booleanProofTasks = booleanProofTasks,
        automaticIntegerRows = request.admitsAutomaticIntegerRows(scenario, profile),
        weightedSource = request.preparedPlan.weightedClauses,
        scorer = request.scorer,
    )
    return PreparedPortfolioExecution.Ready(executor)
}

private fun executePortfolio(
    request: FiniteExecutionRequest,
    callbacks: FiniteExecutionCallbacks,
): FiniteExecutionResult = when (val prepared = preparePortfolioExecution(request)) {
    is PreparedPortfolioExecution.Immediate -> prepared.result

    is PreparedPortfolioExecution.Enumerate -> {
        val scenario = prepared.scenario
        val recipe = (scenario.btPool?.first()?.invoke() ?: BacktrackCatalog.ranked(Kind.CSP).first())
            .editing(scenario.btEdit).capLp(request.lpConfig)
        val params = recipe.build(request.randomSeed ?: 0L, request.onEvent).copy(
            cancellation = request.cancellation, nodeBudget = request.nodeBudget,
            solveBudgetMillis = request.solveBudgetMillis, toleranceCheck = request.toleranceCheck,
            zeroObjectivePricing = request.zeroObjectivePricing,
        )
        executeFixedSatisfy(BacktrackSolver(request.problem, request.lpSolveContext), params,
            request, callbacks, TimeSource.Monotonic.markNow()).withCompleteSearch(true)
    }

    is PreparedPortfolioExecution.Ready -> {
        val start = TimeSource.Monotonic.markNow()
        prepared.executor.use {
            val completed = if (request.optimize) {
                var streamed = 0L
                val onImprovement: (AttributedImprovement) -> Unit = { improvement ->
                    callbacks.onImprovement(improvement.toFiniteImprovement(Duration.ZERO))
                    streamed++
                }
                val result = it.minimize(request.cancellation, onImprovement)
                executePortfolioOptimize(result, streamed, callbacks, start)
            } else {
                executePortfolioSatisfy(it.solve(request.cancellation), callbacks, start)
            }
            completed.nativeObjectiveBound = finiteObjectiveBound(it.nativeObjectiveBound, request.sourceMapping)
            completed.withCompleteSearch(it.completeSearchAdmitted)
        }
    }
}

private fun FiniteExecutionRequest.admitsAutomaticIntegerRows(
    scenario: PortfolioScenario,
    profile: ProblemProfile,
): Boolean {
    if (!optimize || objective == null || scenario.engine != EngineMix.BACKTRACK || scenario.cores != 1 ||
        scenario.explicitArms || scenario.arms != PortfolioScenario.DEFAULT_ARMS ||
        scenario.btPool != null || scenario.annotationArm != null || scenario.diagnosticWorkLimit != null ||
        profile.problemClass != ProblemClass.FiniteCp || problem.numBoolVars != 0
    ) return false
    if (preparedPlan.sourceIntCount == 0 || preparedPlan.sourceBoolCount != 0 ||
        preparedPlan.sourceRealCount != 0
    ) return false
    if (executionOptions.bound[ExecutionOption.integerRowLearning] != null) return false
    val source = preparedPlan.sourceModel ?: return false
    return source.factors.isNotEmpty() &&
        source.factors.all { it is Linear && it.isUnconditional }
}

internal fun clausalDefaultScenario(
    scenario: PortfolioScenario,
    profile: ProblemProfile,
    defaultArms: Int,
    explicitArms: Boolean,
): PortfolioScenario {
    if (explicitArms || defaultArms != autoArms(1) || scenario.arms != defaultArms) return scenario
    if (scenario.cores != 1 || scenario.kind != Kind.CSP || scenario.engine != EngineMix.MIXED) return scenario
    if (profile.problemClass != ProblemClass.Sat || scenario.btPool != null || scenario.lsPool != null ||
        scenario.btEdit != null || scenario.annotationArm != null
    ) {
        return scenario
    }
    return scenario.copy(arms = 2)
}

private fun executePortfolioSatisfy(
    result: SolveResult,
    callbacks: FiniteExecutionCallbacks,
    start: TimeMark,
): FiniteExecutionResult.Completed {
    if (result is SolveResult.Sat) callbacks.onSample(result.assignment)
    return FiniteExecutionResult.Completed(
        verdict = result.finitePortfolioVerdict(),
        stats = result.stats,
        solutions = if (result is SolveResult.Sat) 1 else 0,
        bestSample = null,
        elapsedMs = start.elapsedNow().inWholeMilliseconds,
        terminationReason = (result as? SolveResult.Unknown)?.reason,
    )
}

private fun executePortfolioOptimize(
    result: MinimizeResult,
    streamed: Long,
    callbacks: FiniteExecutionCallbacks,
    start: TimeMark,
): FiniteExecutionResult.Completed {
    val sample = (result as? MinimizeResult.WithSample)?.sample
    if (streamed == 0L && sample != null) callbacks.onSample(sample)
    return FiniteExecutionResult.Completed(
        verdict = result.finitePortfolioVerdict(),
        stats = result.stats,
        solutions = if (streamed > 0L) {
            streamed
        } else if (sample == null) {
            0
        } else {
            1
        },
        bestSample = sample,
        elapsedMs = start.elapsedNow().inWholeMilliseconds,
        unboundedDirection = (result as? MinimizeResult.Unbounded)?.direction,
        terminationReason = result.incompleteReason(),
        gapBound = (result as? MinimizeResult.Optimal)?.gapBound,
    ).also { it.bestScore = (result as? MinimizeResult.WithSample)?.score() }
}

private fun MinimizeResult.WithSample.score(): ObjectiveScore =
    exactObjective?.let(ObjectiveScore::exact) ?: ObjectiveScore.binary64(objective)

internal fun SolveResult.finitePortfolioVerdict(): FiniteExecutionVerdict = when (this) {
    is SolveResult.Sat -> FiniteExecutionVerdict.SAT
    is SolveResult.Unsat -> FiniteExecutionVerdict.UNSAT
    is SolveResult.Unknown -> FiniteExecutionVerdict.UNKNOWN
}

internal fun MinimizeResult.finitePortfolioVerdict(): FiniteExecutionVerdict = when (this) {
    is MinimizeResult.Optimal -> FiniteExecutionVerdict.OPTIMAL
    is MinimizeResult.Unbounded -> FiniteExecutionVerdict.UNBOUNDED
    is MinimizeResult.BestFound -> FiniteExecutionVerdict.BEST_FOUND
    is MinimizeResult.Infeasible -> FiniteExecutionVerdict.UNSAT
    is MinimizeResult.Unknown -> FiniteExecutionVerdict.UNKNOWN
}

private fun MinimizeResult.incompleteReason(): TerminationReason? = when (this) {
    is MinimizeResult.Unknown -> reason
    is MinimizeResult.BestFound -> reason
    else -> null
}

private fun localSearchDryRun(pool: List<() -> LocalSearchRecipe>?): FiniteExecutionResult.DryRun {
    val recipes = pool?.map { it() } ?: LocalSearchCatalog.ranked(Kind.COP)
    return FiniteExecutionResult.DryRun(
        heading = "ls dry-run: ${recipes.size} arm(s)",
        lines = recipes.map { recipe ->
            val sources = recipe.strategy.sources.joinToString(",") { it.source.id.label }
            val restart = recipe.strategy.schedule.restart?.let { it::class.simpleName } ?: "default"
            val temperature = recipe.strategy.schedule.temperature?.let { it::class.simpleName } ?: "none"
            "  ${recipe.label}: sources=[$sources] scoring=${recipe.strategy.scoring} " +
                "acceptance=${recipe.strategy.acceptance} restart=$restart temperature=$temperature"
        },
    )
}

private fun backtrackDryRun(
    problem: BakedProblem,
    lpSolveContext: LpSolveContext,
    pool: List<() -> BacktrackRecipe>?,
    kind: Kind,
    zeroObjectivePricing: LpZeroObjectivePricing,
): FiniteExecutionResult.DryRun {
    val recipes = pool?.map { it() } ?: BacktrackCatalog.ranked(kind)
    val solver = BacktrackSolver(problem, lpSolveContext)
    return FiniteExecutionResult.DryRun(
        heading = "solver dry-run: ${recipes.size} backtrack arm(s)",
        lines = buildList {
            for (recipe in recipes) {
                add("  ${recipe.label}:")
                solver.describe(
                    recipe.build(0L, null).copy(zeroObjectivePricing = zeroObjectivePricing),
                ).lines().forEach { add("    $it") }
            }
        },
    )
}

private fun AttributedImprovement.toFiniteImprovement(preamble: Duration): FiniteImprovement {
    val improvement = result as MinimizeResult.WithSample
    return FiniteImprovement(
        improvement.sample, workerLabel, (elapsed + preamble).inWholeMilliseconds, improvement.objective,
    )
}
