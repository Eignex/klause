package com.eignex.klause.solver.pipeline

import com.eignex.klause.solver.execution.SourceExecutionRequest
import com.eignex.klause.solver.execution.SourceExecutionResult
import com.eignex.klause.solver.open.OpenPreparation
import com.eignex.klause.solver.pipeline.linear.OpenTheoryPipeline
import com.eignex.klause.solver.plan.independentLayout
import com.eignex.klause.solver.source.SourceArithmetic
import com.eignex.klause.solver.source.SourceProblemRoute
import com.eignex.klause.stats.PresolveStats
import kotlin.time.TimeSource

internal fun prepareSourceExecution(request: SourceExecutionRequest): SourceExecutionResult.Prepared {
    val invocation = request.invocation
    val route = invocation.engineRoute as SourceProblemRoute.OpenTheory
    val original = route.request
    val stop = invocation.cancellation or request.theory.cancellation or request.theory.timeout
    if (invocation.arithmetic == SourceArithmetic.NUMERICAL) {
        val mark = TimeSource.Monotonic.markNow()
        val model = invocation.linearSource?.view?.model ?: original.preparedPlan.sourceModel ?: original.model
        val layout = original.componentPlan.factorProjections.forEngineView(model)
            .independentLayout(stop, request.presolveBudget)
        return SourceExecutionResult.Prepared(invocation, model, OpenPreparation(
            model, PresolveStats(components = layout.stats), closedSides = 0, infeasible = false), mark.elapsedNow())
    }
    val preparation = original.withPresolve(
        request.presolveConfig ?: original.presolveConfig,
        cancellation = original.presolveCancellation.withAccounting(
            if (request.presolveBudget != null) request.presolveCancellation else original.presolveCancellation,
        ) or request.presolveCancellation or stop,
        budget = request.presolveBudget ?: original.presolveBudget,
    )
    val mark = TimeSource.Monotonic.markNow()
    val result = OpenTheoryPipeline.prepare(preparation)
    return SourceExecutionResult.Prepared(invocation, original.model, result, mark.elapsedNow())
}
