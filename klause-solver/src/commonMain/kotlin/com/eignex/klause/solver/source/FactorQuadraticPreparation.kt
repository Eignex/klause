package com.eignex.klause.solver.source
import com.eignex.klause.presolve.presolveBudget
import com.eignex.klause.projection.PreparedFactorProjections
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.plan.PreparedExecution
import com.eignex.klause.solver.plan.PreparedPlanDecline
import com.eignex.klause.solver.plan.PreparedSourcePlan
import com.eignex.klause.solver.plan.observedPolynomialPlan
import com.eignex.klause.solver.presolve.OpenPresolveResult
import com.eignex.klause.solver.theory.NonlinearIntegerTheoryRequest
import com.eignex.klause.solver.theory.polynomialRequest
import com.eignex.klause.source.SourceAttachment
import com.eignex.klause.stats.LpStats
import com.eignex.klause.util.ExecutionControl

internal fun prepareFactorQuadratic(
    request: SourceSetupRequest,
    projections: PreparedFactorProjections,
    polynomialStop: ExecutionControl,
    stop: ExecutionControl,
    onLpStats: ((LpStats) -> Unit)?,
): PreparedSourceInvocation {
    val source = request.source.problem
    val boundsStop = request.boundCancellation.withPreparationStop(stop)
    val bounded = when (val result = source.probeSourceBounds(boundsStop, onLpStats)) {
        // A typed quadratic result requires its producing engine's completion certificate.
        OpenPresolveResult.Refuted -> if (request.requiresQuadraticCompletion) {
            source
        } else {
            return PreparedSourceInvocation(request, SourceProblemRoute.Refuted, stop)
        }

        is OpenPresolveResult.Tightened -> result.spec
    }
    if (stop()) return request.declinedInvocation(stop)
    val quadratic = request.quadraticObjective
    val factor = if (quadratic != null && source.semantics.relaxesFeasibility) {
        lowerFactorQuadratic(source, bounded, quadratic, stop) ?: return request.declinedInvocation(
            stop, if (stop()) TerminationReason.Cancelled else TerminationReason.Unsupported,
        )
    } else null
    val working = factor?.lowered ?: bounded
    val plan = working.observedPolynomialPlan(
        request.boundCancellation.presolveBudget(),
        if (factor == null) projections.forEngineView(working) else request.providers.prepare(working),
        polynomialStop, original = source,
    ).bindObjective(request, factor?.linearObjective)
    if (stop()) return request.declinedInvocation(stop)
    val route = if (factor == null) plan.sourceRoute(request, PolynomialRouteForm.EXACT_OBJECTIVE, request.objective)
    else plan.sourceRoute(request, PolynomialRouteForm.FACTOR_MODEL, null)
    return PreparedSourceInvocation(request, route, stop, factorQuadratic = factor)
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
