package com.eignex.klause.solver.source
import com.eignex.klause.config.PipelineConfigException
import com.eignex.klause.ir.LinearSourceExtension
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.QuadraticSourceDefinition
import com.eignex.klause.ir.QuadraticSourceProblem
import com.eignex.klause.ir.SourceExponentialFunction
import com.eignex.klause.ir.SourceFormat
import com.eignex.klause.ir.SourceFunctionResult
import com.eignex.klause.ir.Term
import com.eignex.klause.lowering.lowerQuadraticSource
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solver.objective.toLinearObjective
import com.eignex.klause.source.SourceAttachment
import com.eignex.klause.stats.LpStats
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction

internal fun prepareNumericalQuadraticSource(
    request: SourceSetupRequest,
    quadratic: QuadraticSourceProblem,
    stop: ExecutionControl,
    onLpStats: ((LpStats) -> Unit)?,
): PreparedSourceInvocation {
    if (request.objective != null || request.quadraticObjective != null) {
        throw PipelineConfigException("a quadratic source binds its original objective in the source snapshot")
    }
    val source = quadratic.linearized
    if (quadratic.isAffineMipSource) {
        return prepareLinearSource(request, source, stop, onLpStats, quadratic)
    }
    val lowered = lowerQuadraticSource(
        quadratic, quadratic.working, request.source.settings, stop,
        numerical = quadratic.semantics.relaxesFeasibility,
    ) ?: return request.declinedInvocation(stop)
    val functionResults = quadratic.functionResults + quadratic.functions.map { function ->
        SourceFunctionResult(function.result, function.expected)
    }
    val functionReals = functionResults.mapNotNull { function ->
        if (stop.stoppedAfter()) return request.declinedInvocation(stop)
        val result = lowered.columns[function.result]
        val expected = lowered.columns[function.expected]
        if (Term.isReal(result) && Term.isReal(expected)) Term.realVar(result) to Term.realVar(expected) else null
    }
    val baseView = lowered.retainOriginalSource(source, quadratic.originalColumnCount)
    val view = baseView.withLinearAssumptions(request.linearAssumptions)
        ?: return PreparedSourceInvocation(request, SourceProblemRoute.Refuted, stop)
    val objective = view.objective?.toLinearObjective()
    val hasConstantExponential = quadratic.functions.any {
        it is SourceExponentialFunction && it.base == BigFraction.ONE
    }
    val hasSpatialFunctions = view.exponentialCoordinates.isNotEmpty() || view.circularCoordinates.isNotEmpty() ||
        view.atan2Coordinates.isNotEmpty() || view.elementaryCoordinates.isNotEmpty()
    val hasRealLogic = quadratic.definitions.any { it is QuadraticSourceDefinition.Selection } ||
        source.extensions.any { extension ->
            extension is LinearSourceExtension.Logical &&
                extension.hasRealComparison { !source.variableValues[it].integer }
        }
    val prepared = PreparedLinearSource(view, objective, quadratic = quadratic, functionReals = functionReals)
    fun unsupportedRows() = request.declinedInvocation(stop, TerminationReason.Unsupported, linearSource = prepared)
    if (!hasRealLogic && !view.model.finiteRowsSupported(exactIntegerRows = true)) return unsupportedRows()
    val projections = request.providers.prepare(view.model)
    // The open numerical lane can find an interior point for a strict real comparison.
    val route = view.model.pipelineRoute(
        projections, objective, source.objective?.sense == ObjectiveSense.MAXIMIZE,
        request.boundCancellation, stop,
        onLpStats = onLpStats, routePureRealToTheory = hasRealLogic || hasConstantExponential, numericalLp = true,
        routeLinearToTheory = hasRealLogic || hasConstantExponential,
        spatialSource = quadratic.takeIf { hasSpatialFunctions },
    )
    if (stop()) return request.declinedInvocation(stop)
    if (hasRealLogic && route is SourceProblemRoute.Finite &&
        !view.model.finiteRowsSupported(exactIntegerRows = true)
    ) return unsupportedRows()
    return PreparedSourceInvocation(request, prepared.bind(route), stop, prepared)
}

internal val QuadraticSourceProblem.isAffineMipSource: Boolean
    get() {
        val format = semantics.effective.format
        return (format == SourceFormat.LP || format == SourceFormat.MPS) && hasAffineForm
    }
