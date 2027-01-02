package com.eignex.klause.solver.pipeline

import com.eignex.klause.solver.execution.SourceExecutionResult
import com.eignex.klause.solver.execution.SourceRouteRun
import com.eignex.klause.solver.execution.refuted
import com.eignex.klause.solver.pipeline.finite.executeFiniteRoute
import com.eignex.klause.solver.pipeline.integer.executeIntegerRoute
import com.eignex.klause.solver.pipeline.linear.executeDeclinedRoute
import com.eignex.klause.solver.pipeline.linear.executeNativeSessionRoute
import com.eignex.klause.solver.pipeline.linear.executeOpenLinearRoute
import com.eignex.klause.solver.pipeline.linear.executeUnsupportedOpenRoute
import com.eignex.klause.solver.pipeline.polynomial.executePolynomialRoute
import com.eignex.klause.solver.pipeline.transcendental.executeFunctionRoute
import com.eignex.klause.solver.source.SourceProblemRoute

internal fun SourceRouteRun.executeRoute(): SourceExecutionResult = when (val selected = invocation.route) {
    is SourceProblemRoute.Finite -> executeFiniteRoute()
    is SourceProblemRoute.OpenTheory -> executeOpenLinearRoute(selected)
    is SourceProblemRoute.Polynomial -> executePolynomialRoute(selected)
    is SourceProblemRoute.IntegerPolynomial -> executeIntegerRoute(selected)
    is SourceProblemRoute.Functions -> executeFunctionRoute(selected)
    is SourceProblemRoute.NativeSession -> executeNativeSessionRoute(selected)
    is SourceProblemRoute.UnsupportedOpen -> executeUnsupportedOpenRoute(selected)
    is SourceProblemRoute.Declined -> executeDeclinedRoute(selected)
    SourceProblemRoute.Refuted -> invocation.refuted()
}
