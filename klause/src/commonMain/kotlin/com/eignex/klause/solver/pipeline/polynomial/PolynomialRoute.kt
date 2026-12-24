package com.eignex.klause.solver.pipeline.polynomial

import com.eignex.klause.solver.execution.SourceExecutionResult
import com.eignex.klause.solver.execution.SourceRouteExecutor
import com.eignex.klause.solver.execution.SourceRouteRun
import com.eignex.klause.solver.execution.declineBeforeExecution
import com.eignex.klause.solver.open.PolynomialTheoryRequest
import com.eignex.klause.solver.plan.linearWorkingPlan
import com.eignex.klause.solver.source.SourceProblemRoute
import com.eignex.klause.solver.source.sourceQuadraticObjective
import com.eignex.klause.solver.source.workingGapTolerance
import com.eignex.klause.solver.source.workingLinearObjective

internal object PolynomialRoute : SourceRouteExecutor<SourceProblemRoute.Polynomial> {
    override fun execute(run: SourceRouteRun<SourceProblemRoute.Polynomial>): SourceExecutionResult {
        val request = run.request
        val invocation = run.invocation
        val route = run.route
        val callbacks = run.callbacks
        invocation.declineBeforeExecution(route.preparedPlan)?.let { return it }
        val linearSource = invocation.linearSource
        val polynomial = if (linearSource == null) {
            route.request
        } else {
            PolynomialTheoryRequest(
                route.request.problem,
                route.preparedPlan.linearWorkingPlan(),
                gapTolerance = linearSource.workingGapTolerance(),
            )
        }
        val execution = executePolynomialRoute(
            invocation, polynomial, invocation.workingLinearObjective, invocation.sourceQuadraticObjective,
            request.polynomial, request.presolveConfig, request.presolveCancellation, request.presolveBudget,
            request.cores, request.nodeBudget, callbacks.onLinearIncumbent, callbacks.onQuadraticIncumbent,
        )
        val result = when (execution) {
            is PolynomialRouteExecution.Refuted -> SourceExecutionResult.Refuted(invocation)
            is PolynomialRouteExecution.Declined -> SourceExecutionResult.Declined(invocation, execution.reason)
            is PolynomialRouteExecution.Satisfaction ->
                SourceExecutionResult.Polynomial(invocation, execution.execution)
            is PolynomialRouteExecution.Optimization -> SourceExecutionResult.Quadratic(invocation, execution.execution)
            is PolynomialRouteExecution.NumericalOptimization ->
                SourceExecutionResult.Linear(invocation, execution.execution)
        }
        return result.also {
            it.preparationStats = if (it is SourceExecutionResult.Polynomial) {
                it.result.result.stats.presolve ?: execution.preparationStats
            } else {
                execution.preparationStats
            }
        }
    }
}
