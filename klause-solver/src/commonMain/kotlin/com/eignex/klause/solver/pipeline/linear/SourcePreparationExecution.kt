package com.eignex.klause.solver.pipeline.linear

import com.eignex.klause.ir.Problem
import com.eignex.klause.solver.execution.NativeEvidence
import com.eignex.klause.solver.execution.SourceAnswer
import com.eignex.klause.solver.execution.SourceExecutionRequest
import com.eignex.klause.solver.execution.SourceExecutionResult
import com.eignex.klause.solver.open.OpenPreparation
import com.eignex.klause.solver.plan.independentLayout
import com.eignex.klause.solver.source.PreparedSourceInvocation
import com.eignex.klause.solver.source.SourceArithmetic
import com.eignex.klause.solver.source.SourceProblemRoute
import com.eignex.klause.stats.PresolveStats
import kotlin.time.Duration
import kotlin.time.TimeSource

internal fun prepareSourceExecution(request: SourceExecutionRequest): SourceExecutionResult {
    val invocation = request.invocation
    val route = invocation.route as SourceProblemRoute.OpenTheory
    val original = route.request
    val stop = invocation.cancellation or request.theory.cancellation or request.theory.timeout
    if (invocation.arithmetic == SourceArithmetic.NUMERICAL) {
        val mark = TimeSource.Monotonic.markNow()
        val model = invocation.linearSource?.view?.model ?: original.preparedPlan.sourceModel ?: original.model
        val layout = original.componentPlan.factorProjections.forEngineView(model)
            .independentLayout(stop, request.presolveBudget)
        val unchanged = OpenPreparation(
            model, PresolveStats(components = layout.stats), closedSides = 0, infeasible = false,
        )
        return invocation.prepared(model, unchanged, mark.elapsedNow())
    }
    val preparation = original.withPresolve(
        (request.presolveConfig ?: original.presolveConfig).withTuning(request.tuning.presolve)
            .withSolveLanes(original.model, request.cores),
        cancellation = original.presolveCancellation.withAccounting(
            if (request.presolveBudget != null) request.presolveCancellation else original.presolveCancellation,
        ) or request.presolveCancellation or stop,
        budget = request.presolveBudget ?: original.presolveBudget,
    )
    val mark = TimeSource.Monotonic.markNow()
    val result = OpenTheoryPipeline.prepare(preparation)
    return invocation.prepared(original.model, result, mark.elapsedNow())
}

private fun PreparedSourceInvocation.prepared(
    original: Problem,
    result: OpenPreparation,
    elapsed: Duration,
): SourceExecutionResult = SourceExecutionResult(
    this, SourceAnswer.Prepared, NativeEvidence.Preparation(original, result, elapsed),
)
