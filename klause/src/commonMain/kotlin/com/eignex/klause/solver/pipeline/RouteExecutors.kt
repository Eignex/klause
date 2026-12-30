package com.eignex.klause.solver.pipeline

import com.eignex.klause.solver.execution.SourceExecutionResult
import com.eignex.klause.solver.execution.SourceRouteExecutor
import com.eignex.klause.solver.execution.SourceRouteRun
import com.eignex.klause.solver.execution.refuted
import com.eignex.klause.solver.pipeline.finite.FiniteRoute
import com.eignex.klause.solver.pipeline.integer.IntegerRoute
import com.eignex.klause.solver.pipeline.linear.DeclinedRoute
import com.eignex.klause.solver.pipeline.linear.NativeSessionRoute
import com.eignex.klause.solver.pipeline.linear.OpenLinearRoute
import com.eignex.klause.solver.pipeline.linear.UnsupportedOpenRoute
import com.eignex.klause.solver.pipeline.polynomial.PolynomialRoute
import com.eignex.klause.solver.pipeline.transcendental.FunctionRoute
import com.eignex.klause.solver.source.SourceProblemRoute

internal fun SourceRouteRun<SourceProblemRoute>.executeRoute(): SourceExecutionResult = when (val selected = route) {
    is SourceProblemRoute.Finite -> FiniteRoute.execute(on(selected))
    is SourceProblemRoute.OpenTheory -> OpenLinearRoute.execute(on(selected))
    is SourceProblemRoute.Polynomial -> PolynomialRoute.execute(on(selected))
    is SourceProblemRoute.IntegerPolynomial -> IntegerRoute.execute(on(selected))
    is SourceProblemRoute.Functions -> FunctionRoute.execute(on(selected))
    is SourceProblemRoute.NativeSession -> NativeSessionRoute.execute(on(selected))
    is SourceProblemRoute.UnsupportedOpen -> UnsupportedOpenRoute.execute(on(selected))
    is SourceProblemRoute.Declined -> DeclinedRoute.execute(on(selected))
    SourceProblemRoute.Refuted -> RefutedRoute.execute(on(SourceProblemRoute.Refuted))
}

// Setup already proved the source infeasible, so no engine runs.
private object RefutedRoute : SourceRouteExecutor<SourceProblemRoute.Refuted> {
    override fun execute(run: SourceRouteRun<SourceProblemRoute.Refuted>): SourceExecutionResult =
        run.invocation.refuted()
}
