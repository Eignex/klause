package com.eignex.klause.solver.pipeline.integer

import com.eignex.klause.solver.execution.NativeEvidence
import com.eignex.klause.solver.execution.SourceExecutionResult
import com.eignex.klause.solver.execution.SourceRouteRun
import com.eignex.klause.solver.execution.declineBeforeExecution
import com.eignex.klause.solver.execution.routeWork
import com.eignex.klause.solver.execution.sourceSense
import com.eignex.klause.solver.objective.toQuadraticObjectiveSpec
import com.eignex.klause.solver.open.OpenTheoryExecution
import com.eignex.klause.solver.pipeline.linear.OpenTheoryPipeline
import com.eignex.klause.solver.pipeline.linear.openResult
import com.eignex.klause.solver.pipeline.linear.sourceAnswer
import com.eignex.klause.solver.pipeline.polynomial.boundTo
import com.eignex.klause.solver.pipeline.polynomial.exactSourceArms
import com.eignex.klause.solver.pipeline.polynomial.forwardQuadraticIncumbent
import com.eignex.klause.solver.pipeline.polynomial.hasNoAssumptions
import com.eignex.klause.solver.pipeline.polynomial.numericalResult
import com.eignex.klause.solver.pipeline.polynomial.quadraticResult
import com.eignex.klause.solver.source.SourceArithmetic
import com.eignex.klause.solver.source.SourceProblemRoute
import com.eignex.klause.solver.source.maximizeSourceObjective
import com.eignex.klause.solver.source.numericalProjection
import com.eignex.klause.solver.source.sourceObjective
import com.eignex.klause.solver.source.sourceQuadraticObjective
import com.eignex.klause.solver.source.workingLinearObjective
import com.eignex.klause.solver.theory.NonlinearIntegerTheoryParams
import com.eignex.klause.util.ExecutionControl

internal fun SourceRouteRun.executeIntegerRoute(route: SourceProblemRoute.IntegerPolynomial): SourceExecutionResult {
    invocation.declineBeforeExecution(route.preparedPlan)?.let { return it }
    onScope?.invoke(ExecutionControl.Never, request.polynomial.strategy.hasNoAssumptions)
    val engine = invocation.request.engine
    val affine = invocation.sourceObjective
    val workingAffine = invocation.workingLinearObjective
    val controls = request.nonlinearInteger ?: NonlinearIntegerTheoryParams(polynomial = request.polynomial)
    val params = controls.copy(polynomial = controls.polynomial.boundTo(invocation),
        nodeBudget = controls.nodeBudget ?: request.nodeBudget)
    if (workingAffine != null && invocation.arithmetic == SourceArithmetic.NUMERICAL) {
        val onAccepted = forwardQuadraticIncumbent(callbacks.onLinearIncumbent, callbacks.onQuadraticIncumbent)
        val result = route.request.optimizeNumerically(
            requireNotNull(route.request.numericalProjection), workingAffine,
            invocation.maximizeSourceObjective, params, engine, onAccepted, invocation.factorQuadratic,
            request.tuning,
        )
        val answer = result.sourceAnswer(invocation)
        return if (result is OpenTheoryExecution.Optimize) result.numericalResult(invocation, answer)
        else SourceExecutionResult(invocation, answer, NativeEvidence.Open(result))
    }
    val objective = invocation.sourceQuadraticObjective ?: affine?.toQuadraticObjectiveSpec()
    return if (objective == null) {
        val result = executeNonlinearIntegerWithBlocks(
            route.request, params, engine, request.cores, invocation.arithmetic, request.tuning,
            exactSourceArms(params.polynomial.strategy),
        )
        OpenTheoryExecution.Satisfy(result.result).openResult(invocation, result.routeWork)
    } else {
        val result = OpenTheoryPipeline.minimize(
            route.request,
            objective,
            params,
            engine,
            invocation.sourceSense,
            request.cores,
            callbacks.onQuadraticIncumbent,
            request.tuning,
            exactSourceArms(params.polynomial.strategy),
        )
        result.quadraticResult(invocation)
    }
}
