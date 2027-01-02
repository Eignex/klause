package com.eignex.klause.solver.pipeline.linear

import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solver.execution.SourceExecutionResult
import com.eignex.klause.solver.execution.SourceRouteRun
import com.eignex.klause.solver.execution.boundTo
import com.eignex.klause.solver.execution.declined
import com.eignex.klause.solver.plan.ExecutionOperation
import com.eignex.klause.solver.source.SourceArithmetic
import com.eignex.klause.solver.source.SourceProblemRoute
import com.eignex.klause.solver.source.maximizeSourceObjective

internal fun SourceRouteRun.executeNativeSessionRoute(route: SourceProblemRoute.NativeSession): SourceExecutionResult {
    val optimize = invocation.operation == ExecutionOperation.OPTIMIZE
    if (invocation.arithmetic == SourceArithmetic.UNSUPPORTED) {
        return invocation.declined(TerminationReason.Unsupported)
    }
    if (optimize && invocation.source.embeddedObjectiveSense == null) {
        return invocation.declined(TerminationReason.Unsupported)
    }
    if (!request.sourceArm) {
        return invocation.declined(TerminationReason.RepresentationDeclined)
    }
    val params = request.theory.boundTo(invocation)
    val executed = route.session.solve(
        params,
        optimize = optimize,
        maximize = invocation.maximizeSourceObjective,
    )
    return executed.openResult(invocation)
}
