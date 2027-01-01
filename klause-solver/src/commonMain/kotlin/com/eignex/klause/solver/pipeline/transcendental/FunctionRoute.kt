package com.eignex.klause.solver.pipeline.transcendental

import com.eignex.klause.solver.execution.NativeEvidence
import com.eignex.klause.solver.execution.RouteWork
import com.eignex.klause.solver.execution.SourceExecutionResult
import com.eignex.klause.solver.execution.SourceRouteRun
import com.eignex.klause.solver.execution.declineBeforeExecution
import com.eignex.klause.solver.execution.nativeDeadline
import com.eignex.klause.solver.execution.sourceAnswer
import com.eignex.klause.solver.open.OpenTheoryExecution
import com.eignex.klause.solver.open.TranscendentalAssignment
import com.eignex.klause.solver.open.TranscendentalTheoryParams
import com.eignex.klause.solver.pipeline.linear.OpenTheoryPipeline
import com.eignex.klause.solver.pipeline.linear.openResult
import com.eignex.klause.solver.pipeline.polynomial.quadraticResult
import com.eignex.klause.solver.plan.ExecutionOperation
import com.eignex.klause.solver.source.SourceProblemRoute
import com.eignex.klause.util.ExecutionControl

internal fun SourceRouteRun.executeFunctionRoute(route: SourceProblemRoute.Functions): SourceExecutionResult {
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
        val satisfaction = OpenTheoryPipeline.execute(
            route.request, params, engine, request.cores, request.tuning,
        )
        return SourceExecutionResult(
            invocation, satisfaction.result.sourceAnswer(),
            NativeEvidence.Open(OpenTheoryExecution.Satisfy(satisfaction.result)),
            RouteWork.Transcendental(satisfaction.workSpent, satisfaction.representationDeclined),
        )
    }
    val validate = witnesses?.let { publication ->
        { candidate: TranscendentalAssignment, stop: ExecutionControl ->
            if (publication.accept(candidate, stop)) null else publication.reason
        }
    }
    val result = optimizeTranscendental(
        route.request, params, engine, callbacks.onLinearIncumbent, validate, request.tuning,
    )
    return if (invocation.request.requiresQuadraticCompletion) {
        result.asQuadraticExecution(invocation).quadraticResult(invocation)
    } else {
        result.result.openResult(invocation, RouteWork.Transcendental(result.workSpent, result.representationDeclined))
    }
}
