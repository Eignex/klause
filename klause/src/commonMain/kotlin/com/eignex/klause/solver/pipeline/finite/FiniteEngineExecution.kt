package com.eignex.klause.solver.pipeline.finite

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackRecipe
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.backtrack.NodeBudget
import com.eignex.klause.backtrack.PooledGuidanceObservation
import com.eignex.klause.backtrack.SearchOutcome
import com.eignex.klause.backtrack.toBacktrackParams
import com.eignex.klause.config.pipelineConfigError
import com.eignex.klause.engine.ResumableSolve
import com.eignex.klause.engine.SearchEvent
import com.eignex.klause.engine.terminationReason
import com.eignex.klause.factor.scheduling.Cumulative
import com.eignex.klause.factor.scheduling.Diffn
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.SearchHints
import com.eignex.klause.localsearch.LeafRealCompletion
import com.eignex.klause.localsearch.LocalSearchSolver
import com.eignex.klause.localsearch.PreparedWeightedClauseObjective
import com.eignex.klause.localsearch.WeightedClauseOccurrences
import com.eignex.klause.localsearch.strategy.LocalSearchRecipe
import com.eignex.klause.lp.bounding.LpConfig
import com.eignex.klause.lp.bounding.LpRootPointObservation
import com.eignex.klause.lp.engine.LpQueryObservation
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.meta.weighted.WeightedClauseRelaxation
import com.eignex.klause.portfolio.ArmFault
import com.eignex.klause.portfolio.ArmNeed
import com.eignex.klause.portfolio.AttributedImprovement
import com.eignex.klause.portfolio.BacktrackCatalog
import com.eignex.klause.portfolio.CLAUSAL_COP_DEFAULT_ARMS
import com.eignex.klause.portfolio.CLAUSAL_CSP_DEFAULT_ARMS
import com.eignex.klause.portfolio.EngineMix
import com.eignex.klause.portfolio.FiniteObjectiveBound
import com.eignex.klause.portfolio.Kind
import com.eignex.klause.portfolio.LINEAR_MIP_COP_DEFAULT_ARMS
import com.eignex.klause.portfolio.LocalSearchCatalog
import com.eignex.klause.portfolio.PB_CSP_DEFAULT_ARMS
import com.eignex.klause.portfolio.PortfolioInvocation
import com.eignex.klause.portfolio.PortfolioScenario
import com.eignex.klause.portfolio.ProblemFacts
import com.eignex.klause.portfolio.ResumableBlockSearch
import com.eignex.klause.portfolio.capLp
import com.eignex.klause.portfolio.editing
import com.eignex.klause.portfolio.finiteObjectiveBound
import com.eignex.klause.portfolio.problemProfileOf
import com.eignex.klause.presolve.SourceMapping
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.result.SolveResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.execution.SourceFiniteControls
import com.eignex.klause.solver.neighborhood.JointRepairObservation
import com.eignex.klause.solver.neighborhood.NumericalRepairValidation
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.objective.Objective
import com.eignex.klause.solver.objective.ObjectiveScorer
import com.eignex.klause.solver.objective.OptimalityGap
import com.eignex.klause.solver.objective.WeightedClauseObjective
import com.eignex.klause.solver.open.TheoryParams
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.plan.PreparedSourcePlan
import com.eignex.klause.solver.source.ExecutionOption
import com.eignex.klause.solver.source.ExecutionOptionScope
import com.eignex.klause.solver.source.ExecutionOptions
import com.eignex.klause.solver.source.PreparedSourceInvocation
import com.eignex.klause.solver.source.ProjectedDefinitionHints
import com.eignex.klause.solver.source.autoArms
import com.eignex.klause.solver.source.heuristicHints
import com.eignex.klause.solver.validation.FiniteSourceAcceptance
import com.eignex.klause.stats.ProblemClass
import com.eignex.klause.stats.ProblemProfile
import com.eignex.klause.stats.SolveStats
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.includingStop
import com.eignex.klause.util.runAll
import com.eignex.klause.util.suppressing
import com.eignex.util.concurrent.ExecutionScope
import com.eignex.util.concurrent.executionScope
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
    val searchHints: SearchHints?,
    // Ignored by the fixed route.
    val cores: Int,
    val executionOptions: ExecutionOptions,
    val randomSeed: Long?,
    val defaultArms: Int,
    val lpConfig: LpConfig,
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
    val sourceBlockHints: ProjectedDefinitionHints? = null,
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
        var bestScore: Double? = null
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

internal class ResumableBlockSolve(
    val handle: ResumableSolve,
    val completeSearchAdmitted: Boolean,
    private val statsProvider: () -> SolveStats,
    private val closeOwner: () -> Unit,
) : AutoCloseable {
    private var closed = false
    private var cachedStats: SolveStats? = null

    val stats: SolveStats get() = cachedStats ?: statsProvider()

    override fun close() {
        if (closed) return
        closed = true
        runAll(handle::close, { cachedStats = statsProvider() }, closeOwner)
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
            val plan = planFixedBacktrack(request.fixedPlan(options))
            if (plan.dryRun) return null
            val params = plan.params.copy(
                toleranceCheck = request.toleranceCheck,
                optimalityGap = request.optimalityGap,
            )
            val handle = BacktrackSolver(
                request.problem, request.lpSolveContext, tuning = request.executionOptions.tuning.backtrack,
                lpTuning = request.executionOptions.tuning.lp,
            ).resumable(request.objective, params)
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
                failure.suppressing { executor.close() }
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
            val plan = planFixedBacktrack(request.fixedPlan())
            if (plan.dryRun) return null
            val params = plan.params.copy(toleranceCheck = request.toleranceCheck)
            val handle = BacktrackSolver(
                request.problem, request.lpSolveContext, tuning = request.executionOptions.tuning.backtrack,
                lpTuning = request.executionOptions.tuning.lp,
            ).resumableSolve(params)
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
                failure.suppressing { executor.close() }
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
        return executeFixedSatisfy(
            BacktrackSolver(
                request.problem, request.lpSolveContext, tuning = request.executionOptions.tuning.backtrack,
                lpTuning = request.executionOptions.tuning.lp,
            ),
            controls.params.copy(cancellation = controls.cancellation.includingStop(request.cancellation),
                toleranceCheck = request.toleranceCheck), request, callbacks, start)
    }
    val solved = when (val controls = requireNotNull(request.sourceControls)) {
        is SourceFiniteControls.Backtrack -> BacktrackSolver(
            request.problem, request.lpSolveContext, tuning = request.executionOptions.tuning.backtrack,
            lpTuning = request.executionOptions.tuning.lp,
        ).solve(
            controls.params.copy(cancellation = controls.cancellation.includingStop( request.cancellation),
                toleranceCheck = request.toleranceCheck,
            )
        )
        is SourceFiniteControls.LocalSearch -> request.withLocalSearch(null) {
            it.solve(controls.params.copy(cancellation = controls.cancellation.includingStop(request.cancellation)))
        }
    }
    val sample = (solved as? SolveResult.Sat)?.assignment
    if (sample != null) callbacks.onSample(sample)
    return FiniteExecutionResult.Completed(
        solved.finitePortfolioVerdict(),
        solved.stats,
        if (sample == null) 0L else 1L,
        sample,
        start.elapsedNow().inWholeMilliseconds,
        nativeSourceResult = solved,
        terminationReason = (solved as? SolveResult.Unknown)?.reason,
    )
}

private inline fun <T> FiniteExecutionRequest.withLocalSearch(
    objective: LinearObjective?,
    run: (LocalSearchSolver) -> T,
): T {
    val completion = if (problem.numRealVars > 0) {
        LeafRealCompletion(
            problem, objective, toleranceCheck, numericalLp = lpSolveContext.numericalDeductions,
            lpEngineTuning = executionOptions.tuning.lpEngine,
        )
    } else null
    return try {
        run(LocalSearchSolver(problem, completion = completion).withTuning(executionOptions.tuning.localSearch))
    } finally {
        completion?.close()
    }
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
        result.finitePortfolioVerdict(),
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
        is SourceFiniteControls.Backtrack -> BacktrackSolver(
            request.problem, request.lpSolveContext, tuning = request.executionOptions.tuning.backtrack,
            lpTuning = request.executionOptions.tuning.lp,
        ).minimize(
            objective, controls.params.copy(cancellation = controls.cancellation.includingStop( request.cancellation),
                toleranceCheck = request.toleranceCheck, optimalityGap = request.optimalityGap,
            )
        )
        is SourceFiniteControls.LocalSearch -> request.withLocalSearch(objective) {
            it.minimize(
                objective,
                controls.params.copy(cancellation = controls.cancellation.includingStop(request.cancellation)),
            )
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
            val solver = BacktrackSolver(
                relaxation.problem, request.lpSolveContext, tuning = request.executionOptions.tuning.backtrack,
                lpTuning = request.executionOptions.tuning.lp,
            )
            solver.openImprovements(relaxation.objective, params).use { relaxation.sourceMinimum(it, stop) }
        }

        is SourceFiniteControls.LocalSearch -> {
            val occurrences = WeightedClauseOccurrences.prepare(objective.source, stop)
                ?: return MinimizeResult.Unknown(TerminationReason.Cancelled)
            val solver = LocalSearchSolver(request.problem).withTuning(request.executionOptions.tuning.localSearch)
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
    val plan = FinitePipeline.planFixedBacktrack(request.fixedPlan(options))
    val solver = BacktrackSolver(
        relaxation?.problem ?: request.problem,
        request.lpSolveContext,
        tuning = request.executionOptions.tuning.backtrack,
        lpTuning = request.executionOptions.tuning.lp,
    )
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
    if (!enumerating) return completeSatisfy(solver.solve(params), callbacks, start)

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
    var bestScore: Double? = null
    var reason: TerminationReason? = null
    for (step in solver.improvements(objective, params)) {
        stats = step.stats
        reason = step.incompleteReason()
        when (step) {
            is MinimizeResult.WithSample -> {
                callbacks.onSample(step.sample)
                bestSample = step.sample
                bestScore = step.objective
                solutions++
                if (step is MinimizeResult.Optimal) {
                    return FiniteExecutionResult.Completed(
                        verdict = FiniteExecutionVerdict.OPTIMAL,
                        stats = step.stats,
                        solutions = solutions,
                        bestSample = step.sample,
                        elapsedMs = start.elapsedNow().inWholeMilliseconds,
                        gapBound = step.gapBound,
                    ).also { it.bestScore = step.objective }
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

private fun preparePortfolioExecution(
    request: FiniteExecutionRequest,
    scope: ExecutionScope? = null,
): PreparedPortfolioExecution {
    val requestedBooleanTasks = request.executionOptions.bound[ExecutionOption.booleanProofTasks]
    val booleanTaskScope = !request.optimize &&
        (request.engine == FiniteEngine.MIXED || request.engine == FiniteEngine.BACKTRACK)
    if (requestedBooleanTasks == true && !booleanTaskScope) {
        pipelineConfigError("boolean-proof-tasks requires finite satisfaction")
    }
    val booleanProofTasks = if (booleanTaskScope) requestedBooleanTasks else false
    val plan = FinitePipeline.planPortfolio(
        PortfolioPlanRequest(
            engine = request.engine,
            optimize = request.optimize,
            cores = request.cores,
            executionOptions = request.executionOptions.without(ExecutionOptionScope.PORTFOLIO_PROOF),
            randomSeed = request.randomSeed,
            defaultArms = request.defaultArms,
            lpCeiling = request.lpConfig,
            nodeBudget = request.nodeBudget,
            annotationArm = request.searchHints?.toBacktrackParams(
                request.problem.numBoolVars,
                request.problem.numIntVars,
            ),
            toleranceCheck = request.toleranceCheck,
        ),
    )
    when (plan) {
        is PortfolioPlan.LocalSearchDryRun ->
            return PreparedPortfolioExecution.Immediate(localSearchDryRun(plan.pool))

        is PortfolioPlan.BacktrackDryRun ->
            return PreparedPortfolioExecution.Immediate(
                backtrackDryRun(request.problem, request.lpSolveContext, plan.pool, plan.kind),
            )

        is PortfolioPlan.Execute -> Unit
    }
    if (!request.optimize && (request.allSolutions || (request.solutionCap ?: 1L) > 1L)) {
        return PreparedPortfolioExecution.Enumerate(plan.scenario)
    }
    val weighted = request.preparedPlan.weightedClauses
    val hardProfile = problemProfileOf(request.problem, request.optimize)
    val profile = if (request.problem.numFactors == 0 && (weighted?.numSoftClauses ?: 0) > 0) {
        hardProfile.copy(problemClass = ProblemClass.Sat)
    } else hardProfile
    val initialScenario = plan.scenario.copy(
        numericalLp = request.lpSolveContext.numericalDeductions,
        optimalityGap = request.optimalityGap,
    )
    val weightedScenario = weightedCoreDefaultScenario(
        initialScenario, request.problem, request.objective, request.executionOptions, request.cancellation,
    )
    if (weightedScenario !== initialScenario) {
        request.onPortfolioEvent?.invoke("portfolio", SearchEvent.WorkerAdmission("core-guided/weighted-default",
            admitted = true, requirements = "bounded early trial with historical-reason refinement",
            declines = emptyList(), selected = true))
    }
    val baseScenario = clausalDefaultScenario(
        weightedScenario,
        profile,
        request.defaultArms,
        explicitArms = request.executionOptions.explicitArms,
    )
    val scenario = if (request.optimize && baseScenario.cores == 1 && baseScenario.engine == EngineMix.MIXED &&
        !request.executionOptions.explicitArms && request.defaultArms == autoArms(1) &&
        baseScenario.arms == request.defaultArms && baseScenario.btPool == null && baseScenario.lsPool == null &&
        baseScenario.btEdit == null && baseScenario.annotationArm == null
    ) {
        val facts = when {
            request.scorer != null -> ProblemFacts.ofScored(
                request.problem, profile, baseScenario.lpCeiling, lpTuning = request.executionOptions.tuning.lp,
            )
            weighted == null -> ProblemFacts.of(
                request.problem, profile, baseScenario.lpCeiling, request.objective,
                lpTuning = request.executionOptions.tuning.lp,
            )
            else -> ProblemFacts.ofWeightedClauses(
                request.problem, profile, baseScenario.lpCeiling, weighted.numSoftClauses > 0, null,
                lpTuning = request.executionOptions.tuning.lp,
            )
        }
        defaultOptimizationScenario(
            baseScenario, profile, facts, request.defaultArms, explicitArms = request.executionOptions.explicitArms,
        )
    } else {
        baseScenario
    }
    val executor = FinitePipeline.portfolioExecutor(
        request.problem,
        scenario,
        objective = request.objective,
        onEvent = request.onPortfolioEvent,
        onFault = request.onPortfolioFault,
        preparedPlan = request.preparedPlan,
        cancellation = request.cancellation,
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
                    blockHints = request.sourceBlockHints,
                )
            }
        },
        booleanProofTasks = booleanProofTasks,
        scope = scope,
        weightedSource = request.preparedPlan.weightedClauses,
        scorer = request.scorer,
        bnbTuning = request.executionOptions.tuning.bnb,
        localSearchTuning = request.executionOptions.tuning.localSearch,
        backtrackTuning = request.executionOptions.tuning.backtrack,
        lpTuning = request.executionOptions.tuning.lp,
    )
    return PreparedPortfolioExecution.Ready(executor)
}

private fun executePortfolio(
    request: FiniteExecutionRequest,
    callbacks: FiniteExecutionCallbacks,
): FiniteExecutionResult {
    val model = request.problem
    return if (request.cores > 1 && model.numRealVars > 0 && model.numIntVars == 0 && model.numBoolVars == 0) {
        executionScope(request.cores) { executePortfolio(request, callbacks, preparePortfolioExecution(request, it)) }
    } else executePortfolio(request, callbacks, preparePortfolioExecution(request))
}

private fun executePortfolio(
    request: FiniteExecutionRequest,
    callbacks: FiniteExecutionCallbacks,
    prepared: PreparedPortfolioExecution,
): FiniteExecutionResult = when (prepared) {
    is PreparedPortfolioExecution.Immediate -> prepared.result

    is PreparedPortfolioExecution.Enumerate -> {
        val scenario = prepared.scenario
        val recipe = (scenario.btPool?.first()?.invoke() ?: BacktrackCatalog.ranked(Kind.CSP).first())
            .editing(scenario.btEdit).capLp(request.lpConfig)
        val params = recipe.build(request.randomSeed ?: 0L, request.onEvent).copy(
            cancellation = request.cancellation, nodeBudget = request.nodeBudget,
            solveBudgetMillis = request.solveBudgetMillis, toleranceCheck = request.toleranceCheck,
        )
        executeFixedSatisfy(
            BacktrackSolver(
                request.problem, request.lpSolveContext, tuning = request.executionOptions.tuning.backtrack,
                lpTuning = request.executionOptions.tuning.lp,
            ),
            params,
            request, callbacks, TimeSource.Monotonic.markNow(),
        ).withCompleteSearch(true)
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
                completeSatisfy(it.solve(request.cancellation), callbacks, start)
            }
            completed.nativeObjectiveBound = finiteObjectiveBound(it.nativeObjectiveBound, request.sourceMapping)
            completed.withCompleteSearch(it.completeSearchAdmitted)
        }
    }
}

internal fun clausalDefaultScenario(
    scenario: PortfolioScenario,
    profile: ProblemProfile,
    defaultArms: Int,
    explicitArms: Boolean,
): PortfolioScenario {
    if (explicitArms || defaultArms != autoArms(1) || scenario.arms != defaultArms) return scenario
    if (scenario.cores != 1 || scenario.kind != Kind.CSP || scenario.engine != EngineMix.MIXED) return scenario
    if (scenario.btPool != null || scenario.lsPool != null ||
        scenario.btEdit != null || scenario.annotationArm != null
    ) {
        return scenario
    }
    val arms = when (profile.problemClass) {
        ProblemClass.Sat -> CLAUSAL_CSP_DEFAULT_ARMS
        ProblemClass.PseudoBoolean -> PB_CSP_DEFAULT_ARMS
        else -> return scenario
    }
    return scenario.copy(arms = arms)
}

internal fun defaultOptimizationScenario(
    scenario: PortfolioScenario,
    profile: ProblemProfile,
    facts: ProblemFacts,
    defaultArms: Int,
    explicitArms: Boolean,
): PortfolioScenario {
    if (explicitArms || defaultArms != autoArms(1) || scenario.arms != defaultArms) return scenario
    if (scenario.cores != 1 || scenario.kind != Kind.COP || scenario.engine != EngineMix.MIXED) return scenario
    if (scenario.btPool != null || scenario.lsPool != null ||
        scenario.btEdit != null || scenario.annotationArm != null
    ) {
        return scenario
    }
    val arms = when {
        profile.problemClass == ProblemClass.Sat && facts.offers(ArmNeed.BooleanObjective) -> CLAUSAL_COP_DEFAULT_ARMS
        facts.isLinearMip -> LINEAR_MIP_COP_DEFAULT_ARMS
        else -> return scenario
    }
    return scenario.copy(arms = arms)
}

private fun completeSatisfy(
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
    ).also { it.bestScore = (result as? MinimizeResult.WithSample)?.objective }
}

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
): FiniteExecutionResult.DryRun {
    val recipes = pool?.map { it() } ?: BacktrackCatalog.ranked(kind)
    val solver = BacktrackSolver(problem, lpSolveContext)
    return FiniteExecutionResult.DryRun(
        heading = "solver dry-run: ${recipes.size} backtrack arm(s)",
        lines = buildList {
            for (recipe in recipes) {
                add("  ${recipe.label}:")
                solver.describe(recipe.build(0L, null)).lines().forEach { add("    $it") }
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

private fun FiniteExecutionRequest.fixedPlan(options: ExecutionOptions = executionOptions) = FixedBacktrackPlanRequest(
    annotatedParams = fixedAnnotation(),
    executionOptions = options,
    randomSeed = randomSeed,
    cancellation = cancellation,
    nodeBudget = nodeBudget,
    solveBudgetMillis = solveBudgetMillis,
    lpConfig = lpConfig,
    onEvent = onEvent,
)
