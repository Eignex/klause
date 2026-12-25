package com.eignex.klause.solver.pipeline.integer

import com.eignex.klause.solver.execution.NativeEvidence
import com.eignex.klause.solver.execution.SourceExecutionResult
import com.eignex.klause.solver.execution.SourceRouteExecutor
import com.eignex.klause.solver.execution.SourceRouteRun
import com.eignex.klause.solver.execution.declineBeforeExecution
import com.eignex.klause.solver.execution.routeWork
import com.eignex.klause.solver.execution.sourceAnswer
import com.eignex.klause.solver.execution.sourceSense
import com.eignex.klause.solver.objective.toQuadraticObjectiveSpec
import com.eignex.klause.solver.open.NonlinearIntegerTheoryParams
import com.eignex.klause.solver.open.OpenTheoryExecution
import com.eignex.klause.solver.pipeline.linear.OpenTheoryPipeline
import com.eignex.klause.solver.pipeline.linear.sourceAnswer
import com.eignex.klause.solver.pipeline.polynomial.asQuadraticExecution
import com.eignex.klause.solver.pipeline.polynomial.boundTo
import com.eignex.klause.solver.pipeline.polynomial.forwardQuadraticIncumbent
import com.eignex.klause.solver.pipeline.polynomial.hasNoAssumptions
import com.eignex.klause.solver.pipeline.polynomial.sourceAnswer
import com.eignex.klause.solver.source.SourceArithmetic
import com.eignex.klause.solver.source.SourceProblemRoute
import com.eignex.klause.solver.source.maximizeSourceObjective
import com.eignex.klause.solver.source.numericalProjection
import com.eignex.klause.solver.source.sourceObjective
import com.eignex.klause.solver.source.sourceQuadraticObjective
import com.eignex.klause.solver.source.workingLinearObjective
import com.eignex.klause.util.ExecutionControl

internal object IntegerRoute : SourceRouteExecutor<SourceProblemRoute.IntegerPolynomial> {
    override fun execute(run: SourceRouteRun<SourceProblemRoute.IntegerPolynomial>): SourceExecutionResult {
        val request = run.request
        val invocation = run.invocation
        val route = run.route
        val callbacks = run.callbacks
        invocation.declineBeforeExecution(route.preparedPlan)?.let { return it }
        run.onScope?.invoke(ExecutionControl.Never, request.polynomial.strategy.hasNoAssumptions)
        val engine = invocation.request.engine
        val affine = invocation.sourceObjective
        val workingAffine = invocation.workingLinearObjective
        val controls = request.nonlinearInteger ?: NonlinearIntegerTheoryParams(polynomial = request.polynomial)
        val params = controls.copy(polynomial = controls.polynomial.boundTo(invocation),
            nodeBudget = controls.nodeBudget ?: request.nodeBudget)
        val bnbTuning = request.tuning.bnb
        val lpTuning = request.tuning.lp
        val lpEngineTuning = lpTuning.engine
        if (workingAffine != null && invocation.arithmetic == SourceArithmetic.NUMERICAL) {
            val onAccepted = forwardQuadraticIncumbent(callbacks.onLinearIncumbent, callbacks.onQuadraticIncumbent)
            val result = route.request.optimizeNumerically(
                requireNotNull(route.request.numericalProjection), workingAffine,
                invocation.maximizeSourceObjective, params, engine, onAccepted, invocation.factorQuadratic, bnbTuning,
                lpTuning,
            )
            return if (invocation.request.requiresQuadraticCompletion && result is OpenTheoryExecution.Optimize) {
                val answer = result.sourceAnswer(invocation)
                val quadratic = result.asQuadraticExecution(invocation, answer)
                SourceExecutionResult(
                    invocation, quadratic.result.sourceAnswer(invocation), NativeEvidence.Quadratic(quadratic),
                )
            } else {
                SourceExecutionResult(invocation, result.sourceAnswer(invocation), NativeEvidence.Open(result))
            }
        }
        val objective = invocation.sourceQuadraticObjective ?: affine?.toQuadraticObjectiveSpec()
        return if (objective == null) {
            val result = executeNonlinearIntegerWithBlocks(
                route.request, params, engine, request.cores, invocation.arithmetic, bnbTuning,
                request.tuning.localSearch, request.tuning.backtrack, lpTuning,
            )
            SourceExecutionResult(
                invocation, result.result.sourceAnswer(),
                NativeEvidence.Open(OpenTheoryExecution.Satisfy(result.result)), result.routeWork,
            )
        } else {
            val result = OpenTheoryPipeline.minimize(
                route.request,
                objective,
                params,
                engine,
                invocation.sourceSense,
                request.cores,
                callbacks.onQuadraticIncumbent,
                bnbTuning,
                lpEngineTuning,
            )
            SourceExecutionResult(invocation, result.result.sourceAnswer(invocation), NativeEvidence.Quadratic(result))
        }
    }
}
