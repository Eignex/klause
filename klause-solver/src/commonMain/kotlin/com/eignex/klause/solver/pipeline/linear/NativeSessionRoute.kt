package com.eignex.klause.solver.pipeline.linear

import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solver.execution.NativeEvidence
import com.eignex.klause.solver.execution.SourceExecutionResult
import com.eignex.klause.solver.execution.SourceRouteExecutor
import com.eignex.klause.solver.execution.SourceRouteRun
import com.eignex.klause.solver.execution.boundTo
import com.eignex.klause.solver.execution.declined
import com.eignex.klause.solver.plan.ExecutionOperation
import com.eignex.klause.solver.source.SourceArithmetic
import com.eignex.klause.solver.source.SourceProblemRoute
import com.eignex.klause.solver.source.maximizeSourceObjective

internal object NativeSessionRoute : SourceRouteExecutor<SourceProblemRoute.NativeSession> {
    override fun execute(run: SourceRouteRun<SourceProblemRoute.NativeSession>): SourceExecutionResult {
        val invocation = run.invocation
        val request = run.request
        if (invocation.arithmetic == SourceArithmetic.UNSUPPORTED) {
            return invocation.declined(TerminationReason.Unsupported)
        }
        if (invocation.operation == ExecutionOperation.OPTIMIZE && invocation.source.embeddedObjectiveSense == null) {
            return invocation.declined(TerminationReason.Unsupported)
        }
        if (!request.sourceArm) {
            return invocation.declined(TerminationReason.RepresentationDeclined)
        }
        val params = request.theory.boundTo(invocation)
        val executed = run.route.session.solve(
            params,
            optimize = invocation.operation == ExecutionOperation.OPTIMIZE,
            maximize = invocation.maximizeSourceObjective,
        )
        return SourceExecutionResult(invocation, executed.sourceAnswer(invocation), NativeEvidence.Open(executed))
    }
}
