package com.eignex.klause.solver.pipeline.linear

import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solver.execution.SourceExecutionResult
import com.eignex.klause.solver.execution.SourceRouteRun
import com.eignex.klause.solver.execution.boundTo
import com.eignex.klause.solver.execution.declined
import com.eignex.klause.solver.execution.nativeDeadline
import com.eignex.klause.solver.source.SourceProblemRoute
import com.eignex.klause.solver.source.workingLinearObjective
import com.eignex.klause.solver.theory.incompleteOpenExecution
import com.eignex.klause.solver.theory.preparationStopReason

internal fun SourceRouteRun.executeDeclinedRoute(route: SourceProblemRoute.Declined): SourceExecutionResult {
    val independent = invocation.linearSource?.independentChecks
    if (independent != null) {
        val params = request.theory.boundTo(invocation)
        val objective = invocation.workingLinearObjective
        val result = checkIndependentComponents(independent.projections, independent.components,
            params, objective) { remaining, _ ->
            val stop = remaining.cancellation.includingStop(remaining.timeout)
            incompleteOpenExecution(objective,
                if (stop()) remaining.preparationStopReason(stop) else TerminationReason.Unsupported)
        }
        return result.openResult(invocation)
    }
    val reason = if (invocation.nativeDeadline()()) TerminationReason.Timeout else route.reason
    return invocation.declined(reason)
}
