package com.eignex.klause.solver.pipeline.polynomial

import com.eignex.klause.evidence.SourceValue
import com.eignex.klause.presolve.PresolveConfig
import com.eignex.klause.solver.execution.NativeEvidence
import com.eignex.klause.solver.execution.SourceAnswer
import com.eignex.klause.solver.execution.SourceBound
import com.eignex.klause.solver.execution.SourceExecutionResult
import com.eignex.klause.solver.execution.SourceRouteExecutor
import com.eignex.klause.solver.execution.SourceRouteRun
import com.eignex.klause.solver.execution.declineBeforeExecution
import com.eignex.klause.solver.execution.declined
import com.eignex.klause.solver.execution.refuted
import com.eignex.klause.solver.execution.routeWork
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
import com.eignex.klause.util.ExecutionControl

internal object PolynomialRoute : SourceRouteExecutor<SourceProblemRoute.Polynomial> {
    override fun execute(run: SourceRouteRun<SourceProblemRoute.Polynomial>): SourceExecutionResult {
        val request = run.request
        val invocation = run.invocation
        val route = run.route
        val callbacks = run.callbacks
        run.onScope?.invoke(ExecutionControl.Never, request.polynomial.strategy.hasNoAssumptions)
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
        val effectivePresolve = (request.presolveConfig ?: PresolveConfig.DEFAULT).withTuning(request.tuning.presolve)
        val execution = executePolynomialRoute(
            invocation, polynomial, invocation.workingLinearObjective, invocation.sourceQuadraticObjective,
            request.polynomial, effectivePresolve, request.presolveCancellation, request.presolveBudget,
            request.cores, request.nodeBudget, callbacks.onLinearIncumbent, callbacks.onQuadraticIncumbent,
            request.tuning.bnb, request.tuning.localSearch, request.tuning.backtrack, request.tuning.lpEngine,
        )
        val observed = execution.preparationStats
        return when (execution) {
            is PolynomialRouteExecution.Refuted -> invocation.refuted(observed)
            is PolynomialRouteExecution.Declined -> invocation.declined(execution.reason, observed)
            is PolynomialRouteExecution.Satisfaction -> {
                val satisfaction = execution.execution
                SourceExecutionResult(
                    invocation, satisfaction.result.sourceAnswer(),
                    NativeEvidence.Open(OpenTheoryExecution.Satisfy(satisfaction.result)), satisfaction.routeWork,
                    satisfaction.result.stats.presolve ?: observed,
                )
            }
            is PolynomialRouteExecution.Optimization -> SourceExecutionResult(
                invocation, execution.execution.result.sourceAnswer(invocation),
                NativeEvidence.Quadratic(execution.execution), preparationStats = observed,
            )
            is PolynomialRouteExecution.NumericalOptimization -> if (invocation.request.requiresQuadraticCompletion) {
                val answer = execution.execution.numericalAnswer(invocation)
                val quadratic = execution.execution.asQuadraticExecution(invocation, answer)
                SourceExecutionResult(
                    invocation, quadratic.result.sourceAnswer(invocation),
                    NativeEvidence.Quadratic(quadratic), preparationStats = observed,
                )
            } else {
                SourceExecutionResult(
                    invocation, execution.execution.numericalAnswer(invocation),
                    NativeEvidence.Open(execution.execution), preparationStats = observed,
                )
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
