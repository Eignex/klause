package com.eignex.klause.solver.pipeline.transcendental

import com.eignex.klause.solver.execution.SourceExecutionResult
import com.eignex.klause.solver.execution.SourceRouteExecutor
import com.eignex.klause.solver.execution.SourceRouteRun
import com.eignex.klause.solver.execution.declineBeforeExecution
import com.eignex.klause.solver.execution.nativeDeadline
import com.eignex.klause.solver.execution.sourceAnswer
import com.eignex.klause.solver.execution.sourceSense
import com.eignex.klause.solver.open.TranscendentalAssignment
import com.eignex.klause.solver.open.TranscendentalTheoryParams
import com.eignex.klause.solver.pipeline.linear.OpenTheoryPipeline
import com.eignex.klause.solver.pipeline.linear.sourceAnswer
import com.eignex.klause.solver.pipeline.polynomial.sourceAnswer
import com.eignex.klause.solver.plan.ExecutionOperation
import com.eignex.klause.solver.source.SourceProblemRoute
import com.eignex.klause.solver.source.sourceQuadraticObjective
import com.eignex.klause.util.ExecutionControl

internal object FunctionRoute : SourceRouteExecutor<SourceProblemRoute.Functions> {
    override fun execute(run: SourceRouteRun<SourceProblemRoute.Functions>): SourceExecutionResult {
        val request = run.request
        val invocation = run.invocation
        val route = run.route
        invocation.declineBeforeExecution(route.preparedPlan)?.let { return it }
        val engine = invocation.request.engine
        val controls = request.transcendental ?: TranscendentalTheoryParams(
            maximumWork = request.polynomial.maximumWork,
            maximumDenseCoefficients = request.polynomial.maximumDenseCoefficients,
            maximumMatrixCells = request.polynomial.maximumMatrixCells,
            timeout = request.polynomial.timeout,
            cancellation = request.polynomial.cancellation,
            strategy = request.polynomial.strategy,
        )
        val params = controls.copy(
            cancellation = controls.cancellation.withAccounting(
                if (controls.cancellation.accounting != null) controls.cancellation else invocation.cancellation,
            ) or invocation.cancellation,
            timeout = controls.timeout or invocation.nativeDeadline(),
            nodeBudget = controls.nodeBudget ?: request.nodeBudget,
        )
        if (invocation.operation != ExecutionOperation.OPTIMIZE) {
            val satisfaction = OpenTheoryPipeline.execute(route.request, params, engine, request.cores)
            return SourceExecutionResult.Transcendental(invocation, satisfaction, satisfaction.result.sourceAnswer())
        }
        val validate = run.witnesses?.let { publication ->
            { candidate: TranscendentalAssignment, stop: ExecutionControl ->
                if (publication.accept(candidate, stop)) null else publication.reason
            }
        }
        val result = optimizeTranscendental(route.request, params, engine, run.callbacks.onLinearIncumbent, validate)
        return if (invocation.request.requiresQuadraticCompletion) {
            val quadratic = result.asQuadraticExecution(
                invocation.source.problem, requireNotNull(invocation.sourceQuadraticObjective), invocation.sourceSense,
            )
            SourceExecutionResult.Quadratic(invocation, quadratic, quadratic.result.sourceAnswer(invocation))
        } else {
            SourceExecutionResult.TranscendentalOptimization(invocation, result, result.result.sourceAnswer(invocation))
        }
    }
}
