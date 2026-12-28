package com.eignex.klause.solver.source

import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.QuadraticObjectiveSpec
import com.eignex.klause.presolve.OpenPresolveResult
import com.eignex.klause.presolve.presolveBudget
import com.eignex.klause.projection.PreparedFactorProjections
import com.eignex.klause.projection.withPreparationStop
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.open.NonlinearIntegerTheoryRequest
import com.eignex.klause.solver.open.polynomialRequest
import com.eignex.klause.solver.plan.PreparedExecution
import com.eignex.klause.solver.plan.PreparedPlanDecline
import com.eignex.klause.solver.plan.PreparedSourcePlan
import com.eignex.klause.solver.plan.observedPolynomialPlan
import com.eignex.klause.stats.LpStats
import com.eignex.klause.util.ExecutionControl

internal fun prepareFactorQuadratic(
    request: SourceSetupRequest,
    projections: PreparedFactorProjections,
    polynomialStop: ExecutionControl,
    stop: ExecutionControl,
    onLpStats: ((LpStats) -> Unit)?,
): SourceRouteSelection {
    val source = request.source.problem
    val boundsStop = request.boundCancellation.withPreparationStop(stop)
    val bounded = when (val result = source.probeSourceBounds(boundsStop, onLpStats)) {
        // A typed quadratic result requires its producing engine's completion certificate.
        OpenPresolveResult.Refuted -> if (request.requiresQuadraticCompletion) {
            source
        } else {
            return SourceRouteSelection(request, SourceProblemRoute.Refuted, stop)
        }

        is OpenPresolveResult.Tightened -> result.spec
    }
    if (stop()) return SourceRouteSelection(request, request.declined(), stop)
    val quadratic = request.quadraticObjective
    if (quadratic != null && source.semantics.relaxesFeasibility) {
        return prepareNumericalFactorQuadratic(request, source, bounded, quadratic, polynomialStop, stop)
    }
    val plan = bounded.observedPolynomialPlan(
        request.boundCancellation.presolveBudget(), projections.forEngineView(bounded), polynomialStop,
        original = source,
    ).bindObjective(request)
    if (stop()) return SourceRouteSelection(request, request.declined(), stop)
    val route = plan.sourceRoute(request, PolynomialRouteForm.EXACT_OBJECTIVE, request.objective)
    return SourceRouteSelection(request, route, stop)
}

private fun prepareNumericalFactorQuadratic(
    request: SourceSetupRequest,
    source: Problem,
    bounded: Problem,
    quadratic: QuadraticObjectiveSpec,
    polynomialStop: ExecutionControl,
    stop: ExecutionControl,
): SourceRouteSelection {
    val lowered = lowerFactorQuadratic(source, bounded, quadratic, request.maximize, stop)
        ?: return SourceRouteSelection(
            request,
            request.declined(if (stop()) TerminationReason.Cancelled else TerminationReason.Unsupported),
            stop,
        )
    val sense = if (request.maximize) ObjectiveSense.MAXIMIZE else ObjectiveSense.MINIMIZE
    val plan = lowered.lowered.observedPolynomialPlan(
        request.boundCancellation.presolveBudget(), request.providers.prepare(lowered.lowered), polynomialStop,
        original = source,
    ).withObjective(quadratic, sense, lowered.linearObjective)
    if (stop()) return SourceRouteSelection(request, request.declined(), stop)
    val route = plan.sourceRoute(request, PolynomialRouteForm.FACTOR_MODEL, null)
    return SourceRouteSelection(request, route, stop, factorQuadratic = lowered)
}

private fun PreparedSourcePlan.sourceRoute(
    request: SourceSetupRequest,
    form: PolynomialRouteForm,
    objective: LinearObjective?,
): SourceProblemRoute = when (val execution = execution) {
    is PreparedExecution.Polynomial ->
        SourceProblemRoute.Polynomial(polynomialRequest(), form, objective, request.maximize)

    is PreparedExecution.NonlinearInteger -> SourceProblemRoute.IntegerPolynomial(
        NonlinearIntegerTheoryRequest(execution.source, this),
    )

    else -> request.declined(
        if (decline == PreparedPlanDecline.RESOURCE) {
            TerminationReason.BudgetExhausted
        } else {
            TerminationReason.Unsupported
        },
    )
}
