package com.eignex.klause.solver.pipeline.finite

import com.eignex.klause.config.PipelineConfigException
import com.eignex.klause.solver.execution.SourceExecutionResult
import com.eignex.klause.solver.execution.SourceRouteExecutor
import com.eignex.klause.solver.execution.SourceRouteRun
import com.eignex.klause.solver.execution.boundTo
import com.eignex.klause.solver.source.SourceProblemRoute
import com.eignex.klause.solver.source.requestsFiniteNumericalCompanions
import com.eignex.klause.solver.source.requestsNumericalJointRepair
import com.eignex.klause.util.ExecutionControl

internal object FiniteRoute : SourceRouteExecutor<SourceProblemRoute.Finite> {
    override fun execute(run: SourceRouteRun<SourceProblemRoute.Finite>): SourceExecutionResult {
        val request = run.request
        val invocation = run.invocation
        val callbacks = run.callbacks
        val shape = invocation.finiteShape()
        val finite = request.finiteRequest?.invoke(shape)
            ?: throw PipelineConfigException("finite source execution requires its typed finite controls")
        require(finite.shape === shape) { "finite execution belongs to a different source invocation" }
        invocation.requireFiniteExecution(finite.shape, finite.engine, finite.operation)
        require(request.observers.onRootPoint == null || (finite.cores == 1 && !finite.prepareOnly)) {
            "root point observation requires a single-core finite solve"
        }
        run.onScope?.invoke(
            finite.cancellation or ExecutionControl { finite.deadlineExceeded() },
            finite.toleranceCheck == null,
        )
        val result = FinitePipeline.solve(finite, callbacks.finite, finite.lpSolveContext,
            if (invocation.requestsFiniteNumericalCompanions || invocation.requestsNumericalJointRepair) {
                request.theory.boundTo(invocation)
            } else null,
            request.observers.onLpQuery, request.observers.onGuidance, request.observers.onJointRepair,
            request.observers.onSession, request.observers.onRootPoint)
        return SourceExecutionResult.Finite(invocation, result)
    }
}
