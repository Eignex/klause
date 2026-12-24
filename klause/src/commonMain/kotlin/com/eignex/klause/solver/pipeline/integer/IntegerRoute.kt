package com.eignex.klause.solver.pipeline.integer

import com.eignex.klause.solver.execution.SourceExecutionResult
import com.eignex.klause.solver.execution.SourceRouteExecutor
import com.eignex.klause.solver.execution.SourceRouteRun
import com.eignex.klause.solver.execution.declineBeforeExecution
import com.eignex.klause.solver.execution.sourceAnswer
import com.eignex.klause.solver.execution.sourceSense
import com.eignex.klause.solver.objective.toQuadraticObjectiveSpec
import com.eignex.klause.solver.open.NonlinearIntegerTheoryParams
import com.eignex.klause.solver.pipeline.linear.OpenTheoryPipeline
import com.eignex.klause.solver.pipeline.linear.sourceAnswer
import com.eignex.klause.solver.pipeline.polynomial.boundTo
import com.eignex.klause.solver.pipeline.polynomial.sourceAnswer
import com.eignex.klause.solver.source.SourceArithmetic
import com.eignex.klause.solver.source.SourceProblemRoute
import com.eignex.klause.solver.source.maximizeSourceObjective
import com.eignex.klause.solver.source.numericalProjection
import com.eignex.klause.solver.source.sourceObjective
import com.eignex.klause.solver.source.sourceQuadraticObjective

internal object IntegerRoute : SourceRouteExecutor<SourceProblemRoute.IntegerPolynomial> {
    override fun execute(run: SourceRouteRun<SourceProblemRoute.IntegerPolynomial>): SourceExecutionResult {
        val request = run.request
        val invocation = run.invocation
        val route = run.route
        val callbacks = run.callbacks
        invocation.declineBeforeExecution(route.preparedPlan)?.let { return it }
        val engine = invocation.request.engine
        val affine = invocation.sourceObjective
        val controls = request.nonlinearInteger ?: NonlinearIntegerTheoryParams(polynomial = request.polynomial)
        val params = controls.copy(polynomial = controls.polynomial.boundTo(invocation),
            nodeBudget = controls.nodeBudget ?: request.nodeBudget)
        if (affine != null && invocation.arithmetic == SourceArithmetic.NUMERICAL) {
            val result = route.request.optimizeNumerically(
                requireNotNull(route.request.numericalProjection), affine,
                invocation.maximizeSourceObjective, params, engine, callbacks.onLinearIncumbent,
            )
            return SourceExecutionResult.Linear(invocation, result, result.sourceAnswer(invocation))
        }
        val objective = invocation.sourceQuadraticObjective ?: affine?.toQuadraticObjectiveSpec()
        return if (objective == null) {
            val result = executeNonlinearIntegerWithBlocks(
                route.request, params, engine, request.cores, invocation.arithmetic,
            )
            SourceExecutionResult.Polynomial(invocation, result, result.result.sourceAnswer())
        } else {
            val result = OpenTheoryPipeline.minimize(
                route.request,
                objective,
                params,
                engine,
                invocation.sourceSense,
                request.cores,
                callbacks.onQuadraticIncumbent,
            )
            SourceExecutionResult.Quadratic(invocation, result, result.result.sourceAnswer(invocation))
        }
    }
}
