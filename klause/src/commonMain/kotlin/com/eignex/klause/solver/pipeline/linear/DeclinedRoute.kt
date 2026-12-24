package com.eignex.klause.solver.pipeline.linear

import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solver.execution.NativeEvidence
import com.eignex.klause.solver.execution.SourceExecutionResult
import com.eignex.klause.solver.execution.SourceRouteExecutor
import com.eignex.klause.solver.execution.SourceRouteRun
import com.eignex.klause.solver.execution.boundTo
import com.eignex.klause.solver.execution.declined
import com.eignex.klause.solver.execution.nativeDeadline
import com.eignex.klause.solver.open.incompleteOpenExecution
import com.eignex.klause.solver.open.preparationStopReason
import com.eignex.klause.solver.source.SourceProblemRoute
import com.eignex.klause.solver.source.workingLinearObjective
import com.eignex.klause.util.includingStop

internal object DeclinedRoute : SourceRouteExecutor<SourceProblemRoute.Declined> {
    override fun execute(run: SourceRouteRun<SourceProblemRoute.Declined>): SourceExecutionResult {
        val request = run.request
        val invocation = run.invocation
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
            return SourceExecutionResult(invocation, result.sourceAnswer(invocation), NativeEvidence.Open(result))
        }
        val reason = if (invocation.nativeDeadline()()) TerminationReason.Timeout else run.route.reason
        return invocation.declined(reason)
    }
}
