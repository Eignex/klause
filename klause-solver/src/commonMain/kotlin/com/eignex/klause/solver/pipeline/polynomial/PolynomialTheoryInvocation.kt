package com.eignex.klause.solver.pipeline.polynomial

import com.eignex.klause.result.SolveResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.result.withStats
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.open.OpenTheoryResult
import com.eignex.klause.solver.pipeline.linear.OpenTheoryPipeline
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.plan.admission
import com.eignex.klause.solver.plan.sourceSemantics
import com.eignex.klause.solver.source.EngineTuning
import com.eignex.klause.solver.theory.PolynomialTheoryExecution
import com.eignex.klause.solver.theory.PolynomialTheoryParams
import com.eignex.klause.solver.theory.PolynomialTheoryRequest
import com.eignex.klause.solver.theory.PolynomialTheoryStats
import com.eignex.klause.solver.theory.resolvedModel
import com.eignex.klause.solver.theory.withSourceSemantics
import com.eignex.klause.source.SourceSolveArm
import com.eignex.klause.stats.SolveStats

internal fun PolynomialTheoryRequest.capture(sample: Sample): Sample = Sample(
    BooleanArray(problem.sourceBoolCount) { sample.boolValue(it) },
    sample.ints,
    DoubleArray(problem.sourceRealCount) { sample.approximateRealValue(it) },
    algebraicReals = requireNotNull(sample.algebraicReals).take(problem.sourceRealCount),
)

// Execute a pipeline-selected polynomial source as one complete exact invocation.
// Only original declared coordinates leave the pipeline; lowering auxiliaries remain private.
@Suppress("LongParameterList")
internal fun OpenTheoryPipeline.execute(
    request: PolynomialTheoryRequest,
    params: PolynomialTheoryParams = PolynomialTheoryParams(),
    engine: FiniteEngine = FiniteEngine.MIXED,
    cores: Int = 1,
    tuning: EngineTuning = EngineTuning.DEFAULT,
    sourceArms: List<SourceSolveArm> = emptyList(),
): PolynomialTheoryExecution = executePolynomial(
    request, params, engine, cores, tuning, sourceArms,
).withSourceSemantics(request.preparedPlan.sourceSemantics)

@Suppress("LongParameterList")
internal fun executePolynomial(
    request: PolynomialTheoryRequest,
    params: PolynomialTheoryParams,
    engine: FiniteEngine,
    cores: Int,
    tuning: EngineTuning = EngineTuning.DEFAULT,
    sourceArms: List<SourceSolveArm> = emptyList(),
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
    if (!request.preparedPlan.capabilities.admission(engine).runnable) {
        return incomplete(TerminationReason.Unsupported, PolynomialTheoryStats(), SolveStats.EMPTY)
    }
    val shared = request.resolvedModel()
    val service = shared.serviceOrNull
        ?: return incomplete(TerminationReason.Unsupported, PolynomialTheoryStats(), SolveStats.EMPTY)
    val scope = PolynomialInvocationScope(
        service, params, concurrent = cores > 1 && engine != FiniteEngine.FIXED,
        tuning = tuning,
    )
    val solved = PolynomialStrategyAdapters(
        request.preparedPlan, shared, scope, params.strategy, stop, cores,
        tuning, sourceArms,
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
                result.assignment, params, scope.cancellation, tuning,
            )
            stats = scope.stats
            if (sample == null) return incomplete(
                params.sourceVerificationReason(scope.cancellation), stats, result.stats,
            )
            val published = request.publishedAssignment(sample)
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
