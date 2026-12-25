package com.eignex.klause.solver.pipeline.polynomial

import com.eignex.klause.backtrack.BacktrackTuning
import com.eignex.klause.bnb.BnbTuning
import com.eignex.klause.localsearch.LocalSearchTuning
import com.eignex.klause.lp.engine.LpEngineTuning
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.result.SolveResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.result.withStats
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.objective.OptimalityGap
import com.eignex.klause.solver.open.OpenTheoryAssignment
import com.eignex.klause.solver.open.OpenTheoryResult
import com.eignex.klause.solver.open.PolynomialOptimizationExecution
import com.eignex.klause.solver.open.PolynomialTheoryExecution
import com.eignex.klause.solver.open.PolynomialTheoryParams
import com.eignex.klause.solver.open.PolynomialTheoryRequest
import com.eignex.klause.solver.open.PolynomialTheoryStats
import com.eignex.klause.solver.open.resolvedModel
import com.eignex.klause.solver.open.withSourceSemantics
import com.eignex.klause.solver.pipeline.linear.OpenTheoryPipeline
import com.eignex.klause.solver.plan.ExecutionOperation
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.plan.admission
import com.eignex.klause.solver.plan.sourceSemantics
import com.eignex.klause.stats.SolveStats
import com.eignex.klause.theory.qfnra.ExactNraAssignment
import com.eignex.util.numbers.bigIntOf

// Optimize a finite objective while completing continuous coordinates exactly.
// Continuous objective coefficients are unsupported; heuristic strategies publish incumbents only.
internal fun OpenTheoryPipeline.minimize(
    request: PolynomialTheoryRequest,
    objective: LinearObjective,
    params: PolynomialTheoryParams = PolynomialTheoryParams(),
    engine: FiniteEngine = FiniteEngine.MIXED,
): PolynomialOptimizationExecution = minimize(request, objective, params, engine, 1)

internal fun OpenTheoryPipeline.minimize(
    request: PolynomialTheoryRequest,
    objective: LinearObjective,
    params: PolynomialTheoryParams,
    engine: FiniteEngine,
    cores: Int,
): PolynomialOptimizationExecution = minimize(request, objective, params, engine, cores, BnbTuning.DEFAULT)

@Suppress("LongParameterList")
internal fun OpenTheoryPipeline.minimize(
    request: PolynomialTheoryRequest,
    objective: LinearObjective,
    params: PolynomialTheoryParams,
    engine: FiniteEngine,
    cores: Int,
    bnbTuning: BnbTuning,
    localSearchTuning: LocalSearchTuning = LocalSearchTuning.DEFAULT,
    backtrackTuning: BacktrackTuning = BacktrackTuning.DEFAULT,
    lpEngineTuning: LpEngineTuning = LpEngineTuning.DEFAULT,
): PolynomialOptimizationExecution = minimizePolynomial(
    request, objective, params, engine, cores, bnbTuning, localSearchTuning, backtrackTuning, lpEngineTuning,
).withSourceSemantics(request.preparedPlan.sourceSemantics)

@Suppress("LongParameterList")
private fun minimizePolynomial(
    request: PolynomialTheoryRequest,
    objective: LinearObjective,
    params: PolynomialTheoryParams,
    engine: FiniteEngine,
    cores: Int,
    bnbTuning: BnbTuning = BnbTuning.DEFAULT,
    localSearchTuning: LocalSearchTuning = LocalSearchTuning.DEFAULT,
    backtrackTuning: BacktrackTuning = BacktrackTuning.DEFAULT,
    lpEngineTuning: LpEngineTuning = LpEngineTuning.DEFAULT,
): PolynomialOptimizationExecution {
    require(cores > 0)
    val stop = params.timeout.withAccounting(params.cancellation) or params.cancellation
    val operation = request.preparedPlan.withObjective(objective)
    if (objective.realCoefficientValues.any { it != 0.0 } ||
        !operation.capabilities.admission(engine, ExecutionOperation.OPTIMIZE).runnable
    ) {
        return PolynomialOptimizationExecution(
            MinimizeResult.Unknown(TerminationReason.Unsupported, SolveStats.EMPTY),
            PolynomialTheoryStats(),
        )
    }
    val shared = request.resolvedModel()
    val scope = PolynomialInvocationScope(
        shared.service, params, concurrent = cores > 1 && engine != FiniteEngine.FIXED,
        bnbTuning = bnbTuning, lpEngineTuning = lpEngineTuning,
    )
    val gap = request.gapTolerance?.takeUnless { it.isExact }
    val strategy = if (gap == null) params.strategy else params.strategy.copy(
        backtrack = params.strategy.backtrack.copy(
            optimalityGap = OptimalityGap(gap, integral = true)))
    val completed = PolynomialStrategyAdapters(
        operation, shared, scope, strategy, stop, cores, localSearchTuning, backtrackTuning, lpEngineTuning,
    ).minimize(objective, engine)
    val result = when (completed) {
        is MinimizeResult.Optimal -> completed.copy(sample = request.capture(completed.sample))
        is MinimizeResult.BestFound -> completed.copy(sample = request.capture(completed.sample))
        is MinimizeResult.Unbounded -> completed.copy(sample = request.capture(completed.sample))
        else -> completed
    }
    val nativeStopped = scope.stopped
    val reason = when {
        params.timeout() -> TerminationReason.Timeout
        stop() -> TerminationReason.Cancelled
        else -> TerminationReason.BudgetExhausted
    }
    val published = if (!stop() && !nativeStopped) {
        result
    } else {
        when (result) {
            is MinimizeResult.WithSample -> MinimizeResult.BestFound(
                result.sample, result.objective, reason, result.stats,
            )
            else -> MinimizeResult.Unknown(reason, result.stats)
        }
    }
    return PolynomialOptimizationExecution(published, scope.stats)
}

internal fun PolynomialTheoryRequest.capture(sample: Sample): Sample = Sample(
    BooleanArray(problem.sourceBoolCount) { sample.boolValue(it) },
    sample.ints,
    DoubleArray(problem.sourceRealCount) { sample.approximateRealValue(it) },
    algebraicReals = requireNotNull(sample.algebraicReals).take(problem.sourceRealCount),
)

// Execute a pipeline-selected polynomial source as one complete exact invocation.
// Only original declared coordinates leave the pipeline; lowering auxiliaries remain private.
internal fun OpenTheoryPipeline.execute(
    request: PolynomialTheoryRequest,
    params: PolynomialTheoryParams = PolynomialTheoryParams(),
    engine: FiniteEngine = FiniteEngine.MIXED,
): PolynomialTheoryExecution = execute(request, params, engine, 1)

internal fun OpenTheoryPipeline.execute(
    request: PolynomialTheoryRequest,
    params: PolynomialTheoryParams,
    engine: FiniteEngine,
    cores: Int,
): PolynomialTheoryExecution = execute(request, params, engine, cores, BnbTuning.DEFAULT)

@Suppress("LongParameterList")
internal fun OpenTheoryPipeline.execute(
    request: PolynomialTheoryRequest,
    params: PolynomialTheoryParams,
    engine: FiniteEngine,
    cores: Int,
    bnbTuning: BnbTuning,
    localSearchTuning: LocalSearchTuning = LocalSearchTuning.DEFAULT,
    backtrackTuning: BacktrackTuning = BacktrackTuning.DEFAULT,
    lpEngineTuning: LpEngineTuning = LpEngineTuning.DEFAULT,
): PolynomialTheoryExecution = executePolynomial(
    request, params, engine, cores, bnbTuning, localSearchTuning, backtrackTuning, lpEngineTuning,
).withSourceSemantics(request.preparedPlan.sourceSemantics)

@Suppress("LongParameterList")
internal fun executePolynomial(
    request: PolynomialTheoryRequest,
    params: PolynomialTheoryParams,
    engine: FiniteEngine,
    cores: Int,
    bnbTuning: BnbTuning = BnbTuning.DEFAULT,
    localSearchTuning: LocalSearchTuning = LocalSearchTuning.DEFAULT,
    backtrackTuning: BacktrackTuning = BacktrackTuning.DEFAULT,
    lpEngineTuning: LpEngineTuning = LpEngineTuning.DEFAULT,
): PolynomialTheoryExecution {
    require(cores > 0)
    val stop = params.timeout.withAccounting(params.cancellation) or params.cancellation
    fun incomplete(
        reason: TerminationReason,
        stats: PolynomialTheoryStats,
        searchStats: SolveStats,
    ): PolynomialTheoryExecution = PolynomialTheoryExecution(
        OpenTheoryResult.Unknown(
            reason,
            searchStats.copy(
                run = searchStats.run.copy(timedOut = reason == TerminationReason.Timeout),
            )
        ),
        stats,
    )
    val source = request.problem
    if (!request.preparedPlan.capabilities.admission(engine).runnable) {
        return incomplete(TerminationReason.Unsupported, PolynomialTheoryStats(), SolveStats.EMPTY)
    }
    val shared = request.resolvedModel()
    val scope = PolynomialInvocationScope(
        shared.service, params, concurrent = cores > 1 && engine != FiniteEngine.FIXED,
        bnbTuning = bnbTuning, lpEngineTuning = lpEngineTuning,
    )
    val solved = PolynomialStrategyAdapters(
        request.preparedPlan, shared, scope, params.strategy, stop, cores,
        localSearchTuning, backtrackTuning, lpEngineTuning,
    ).solve(engine)
    val result = solved.withStats(request.preparationStats(solved.stats))
    var stats = scope.stats
    if (stop()) {
        return incomplete(
            if (params.timeout()) TerminationReason.Timeout else TerminationReason.Cancelled,
            stats,
            result.stats,
        )
    }
    return when (result) {
        is SolveResult.Sat -> {
            val sample = request.reconstructSource(
                result.assignment, params, scope.cancellation, bnbTuning, lpEngineTuning,
            )
            stats = scope.stats
            if (sample == null) return incomplete(
                params.sourceVerificationReason(scope.cancellation), stats, result.stats,
            )
            val assignment = ExactNraAssignment(
                BooleanArray(source.sourceBoolCount) { sample.boolValue(it) },
                List(source.sourceRealCount) { requireNotNull(sample.algebraicReals)[it] },
            )
            val exact = OpenTheoryAssignment.ExactNra(assignment)
            val published = if (shared.source.numIntVars == 0) exact else OpenTheoryAssignment.Rebuilt(
                exact,
                assignment.bools,
                Array(shared.source.numIntVars) { bigIntOf(sample.intValue(it)) },
            )
            if (stop()) {
                incomplete(
                    params.sourceVerificationReason(scope.cancellation),
                    stats,
                    result.stats,
                )
            } else {
                PolynomialTheoryExecution(OpenTheoryResult.Sat(published, result.stats), stats)
            }
        }

        is SolveResult.Unsat -> PolynomialTheoryExecution(OpenTheoryResult.Unsat(result.stats), stats)

        is SolveResult.Unknown -> incomplete(
            if (scope.stopped) {
                TerminationReason.BudgetExhausted
            } else {
                result.reason
            },
            stats,
            result.stats,
        ).copy(
            resource = scope.resource,
        )
    }
}
