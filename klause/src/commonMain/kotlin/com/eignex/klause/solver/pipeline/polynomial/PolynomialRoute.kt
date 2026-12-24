package com.eignex.klause.solver.pipeline.polynomial

import com.eignex.klause.evidence.SourceValue
import com.eignex.klause.solver.execution.SourceAnswer
import com.eignex.klause.solver.execution.SourceBound
import com.eignex.klause.solver.execution.SourceExecutionResult
import com.eignex.klause.solver.execution.SourceRouteExecutor
import com.eignex.klause.solver.execution.SourceRouteRun
import com.eignex.klause.solver.execution.declineBeforeExecution
import com.eignex.klause.solver.execution.sourceAnswer
import com.eignex.klause.solver.execution.sourceValue
import com.eignex.klause.solver.open.OpenTheoryExecution
import com.eignex.klause.solver.open.OpenTheoryOptimum
import com.eignex.klause.solver.open.PolynomialTheoryRequest
import com.eignex.klause.solver.pipeline.linear.sourceAnswer
import com.eignex.klause.solver.plan.linearWorkingPlan
import com.eignex.klause.solver.source.PreparedSourceInvocation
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
            is PolynomialRouteExecution.Satisfaction -> SourceExecutionResult.Polynomial(
                invocation, execution.execution, execution.execution.result.sourceAnswer(),
            )
            is PolynomialRouteExecution.Optimization -> SourceExecutionResult.Quadratic(
                invocation, execution.execution, execution.execution.result.sourceAnswer(invocation),
            )
            is PolynomialRouteExecution.NumericalOptimization -> SourceExecutionResult.Linear(
                invocation, execution.execution, execution.execution.numericalAnswer(invocation),
            )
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

// The numerical search states a ray's base value in the source's own direction, and an optimum without a rational value
// as a bounded point beside the bound that closed its gap.
private fun OpenTheoryExecution.Optimize.numericalAnswer(invocation: PreparedSourceInvocation): SourceAnswer {
    (result as? OpenTheoryOptimum.Unbounded)?.let {
        return SourceAnswer.Unbounded(it.witness, SourceValue.Rational(it.value))
    }
    val answer = sourceAnswer(invocation)
    val bound = evidence.nonrationalGapBound
    if (bound == null || answer !is SourceAnswer.Incumbent) return answer
    return SourceAnswer.Optimal(answer.point, answer.value, SourceBound(invocation.sourceValue(bound), strict = false))
}
