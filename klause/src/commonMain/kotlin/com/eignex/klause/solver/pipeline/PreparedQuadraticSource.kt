package com.eignex.klause.solver.pipeline

import com.eignex.klause.ir.LinearSourceExtension
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.QuadraticSourceDefinition
import com.eignex.klause.ir.QuadraticSourceProblem
import com.eignex.klause.ir.SourceExponentialFunction
import com.eignex.klause.ir.SourceFormat
import com.eignex.klause.ir.SourceFunctionResult
import com.eignex.klause.ir.Term
import com.eignex.klause.lowering.lowerQuadraticSource
import com.eignex.klause.solver.objective.toLinearObjective
import com.eignex.klause.solver.result.LpStats
import com.eignex.klause.solver.result.TerminationReason
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction

internal fun prepareNumericalQuadraticSource(
    request: SourceSetupRequest,
    quadratic: QuadraticSourceProblem,
    stop: ExecutionControl,
    onLpStats: ((LpStats) -> Unit)?,
): SourceRouteSelection {
    if (request.objective != null || request.quadraticObjective != null) {
        throw PipelineConfigException("a quadratic source binds its original objective in the source snapshot")
    }
    fun interrupted(): SourceRouteSelection =
        SourceRouteSelection(request, SourceProblemRoute.NativeFormula(null), stop)
    val source = quadratic.linearized
    val format = source.semantics.effective.format
    if (!request.linearToleranceEnvelope && (format == SourceFormat.LP || format == SourceFormat.MPS) &&
        quadratic.isAffineSource()
    ) return prepareLinearSource(request, source, stop, onLpStats)
    val bands = quadratic.working.numericalSourceBands(source, stop) ?: return interrupted()
    val lowered = lowerQuadraticSource(quadratic, bands, request.source.settings, stop) ?: return interrupted()
    val functionResults = quadratic.functionResults + quadratic.functions.map { function ->
        SourceFunctionResult(function.result, function.expected)
    }
    val functionReals = functionResults.mapNotNull { function ->
        stop.charge(1L)
        if (stop()) return interrupted()
        val result = lowered.columns[function.result]
        val expected = lowered.columns[function.expected]
        if (Term.isReal(result) && Term.isReal(expected)) Term.realVar(result) to Term.realVar(expected) else null
    }
    val view = lowered.retainOriginalSource(source, quadratic.originalColumnCount)
    val objective = view.objective?.toLinearObjective()
    val hasConstantExponential = quadratic.functions.any {
        it is SourceExponentialFunction && it.base == BigFraction.ONE
    }
    val hasSpatialFunctions = view.exponentialCoordinates.isNotEmpty() || view.circularCoordinates.isNotEmpty() ||
        view.atan2Coordinates.isNotEmpty()
    val prepared = PreparedLinearSource(view, objective, claimsCoverTolerance = false,
        acceptedObjectiveBound = null, quadratic = quadratic, functionReals = functionReals,
        workingToleranceDeclarations = bands.variableValues.takeIf {
            quadratic.hasSourceRoot || hasSpatialFunctions || hasConstantExponential ||
                quadratic.functionResults.isNotEmpty()
        })
    val hasRealLogic = quadratic.definitions.any { it is QuadraticSourceDefinition.Selection } ||
        source.extensions.any { extension ->
            extension is LinearSourceExtension.Logical &&
                extension.hasRealComparison { !source.variableValues[it].integer }
        }
    fun unsupportedRows() = SourceRouteSelection(
        request, SourceProblemRoute.NativeFormula(null, TerminationReason.Unsupported), stop, prepared,
    )
    if (!hasRealLogic && !view.model.finiteRowsSupported(exactIntegerRows = true)) return unsupportedRows()
    val projections = request.providers.prepare(view.model)
    // The open numerical lane can find an interior point for a strict real comparison.
    val route = view.model.pipelineRoute(
        projections, objective, source.objective?.sense == ObjectiveSense.MAXIMIZE,
        request.boundCancellation or stop, stop,
        onLpStats = onLpStats, routePureRealToTheory = hasRealLogic || hasConstantExponential, numericalLp = true,
        routeLinearToTheory = hasRealLogic || hasConstantExponential,
        spatialSource = quadratic.takeIf { hasSpatialFunctions },
    )
    if (stop()) return interrupted()
    if (hasRealLogic && route is SourceProblemRoute.Finite &&
        !view.model.finiteRowsSupported(exactIntegerRows = true)
    ) return unsupportedRows()
    return SourceRouteSelection(request, prepared.bind(route, request.source.originalSource), stop, prepared)
}

private fun QuadraticSourceProblem.isAffineSource(): Boolean = linearized === working &&
    linearized.variableValues.size == originalColumnCount && definitions.isEmpty() && hardRows.isEmpty() &&
    functions.isEmpty() && functionResults.isEmpty() && linearized.extensions.none { it is LinearSourceExtension.Logical }
