package com.eignex.klause.solver.pipeline.polynomial

import com.eignex.klause.solver.execution.PinnedSearchCompletion
import com.eignex.klause.solver.execution.SourceRouteRun
import com.eignex.klause.solver.open.PolynomialStrategyParams
import com.eignex.klause.solver.plan.ExecutionOperation
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.source.SourceArithmetic
import com.eignex.klause.solver.source.SourcePointCompletion
import com.eignex.klause.solver.source.SourceSolveArm
import com.eignex.klause.solver.source.solveArms
import com.eignex.klause.util.ExecutionControl

// The searches the source brings to an exact run of the mixed portfolio for one solution or the best one. They know
// neither assumptions nor the hooks of the caller, so a run that has any goes without them.
internal fun SourceRouteRun<*>.exactSourceArms(strategy: PolynomialStrategyParams): List<SourceSolveArm> {
    val hosted = request.sourceArm && invocation.operation != ExecutionOperation.ENUMERATE &&
        invocation.arithmetic == SourceArithmetic.EXACT && invocation.linearSource == null &&
        invocation.request.engine == FiniteEngine.MIXED && strategy.supportsBlockDecomposition
    return if (hosted) invocation.solveArms else emptyList()
}

// Completes the points of a source arm in the lane [open] answers. Most arms never reach a point, and the lane opens a
// theory invocation of its own whose component meters polynomial work into the search handle.
internal fun polynomialPointCompletion(
    cancellation: ExecutionControl,
    open: () -> NonlinearRealWorkerAdapter.Polynomial,
): SourcePointCompletion {
    val lane by lazy(LazyThreadSafetyMode.NONE, open)
    return PinnedSearchCompletion(cancellation) { point, slice ->
        lane.extending(point, slice)
    }
}
