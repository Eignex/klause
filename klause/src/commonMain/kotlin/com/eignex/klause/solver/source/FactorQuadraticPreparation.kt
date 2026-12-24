package com.eignex.klause.solver.source

import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.QuadraticObjectiveSpec
import com.eignex.klause.presolve.OpenPresolveResult
import com.eignex.klause.presolve.observePreparation
import com.eignex.klause.presolve.preparationInterrupted
import com.eignex.klause.presolve.presolveBudget
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solver.PreparedFactorProjections
import com.eignex.klause.solver.open.NonlinearIntegerTheoryRequest
import com.eignex.klause.solver.open.polynomialRequest
import com.eignex.klause.solver.plan.PreparedExecution
import com.eignex.klause.solver.plan.PreparedPlanDecline
import com.eignex.klause.solver.plan.preparePolynomialExecutionPlan
import com.eignex.klause.solver.withPreparationStop
import com.eignex.klause.stats.LpStats
import com.eignex.klause.stats.PresolveLane
import com.eignex.klause.stats.PresolvePreparationStage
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
    val plan = request.boundCancellation.presolveBudget().observePreparation(
        PresolvePreparationStage.SOURCE_ENCODER, PresolveLane.SOURCE, bounded, polynomialStop,
    ) { token, observation ->
        bounded.preparePolynomialExecutionPlan(
            original = source,
            providers = request.providers,
            projections = projections.forEngineView(bounded),
            cancellation = token,
        ).also { if (it.decline == PreparedPlanDecline.RESOURCE) observation.preparationInterrupted() }
    }.let { prepared ->
        quadratic?.let {
            prepared.withObjective(it, if (request.maximize) ObjectiveSense.MAXIMIZE else ObjectiveSense.MINIMIZE)
        } ?: prepared.withObjective(requireNotNull(request.objective), request.maximize)
    }
    if (stop()) return SourceRouteSelection(request, request.declined(), stop)
    val route = when (val execution = plan.execution) {
        is PreparedExecution.Polynomial -> SourceProblemRoute.Polynomial(
            plan.polynomialRequest(), PolynomialRouteForm.EXACT_OBJECTIVE, request.objective, request.maximize,
        )

        is PreparedExecution.NonlinearInteger -> SourceProblemRoute.IntegerPolynomial(
            NonlinearIntegerTheoryRequest(execution.source, plan),
        )

        else -> request.declined(
            if (plan.decline == PreparedPlanDecline.RESOURCE) {
                TerminationReason.BudgetExhausted
            } else {
                TerminationReason.Unsupported
            },
        )
    }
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
    val loweredProjections = request.providers.prepare(lowered.lowered)
    val sense = if (request.maximize) ObjectiveSense.MAXIMIZE else ObjectiveSense.MINIMIZE
    val plan = request.boundCancellation.presolveBudget().observePreparation(
        PresolvePreparationStage.SOURCE_ENCODER, PresolveLane.SOURCE, lowered.lowered, polynomialStop,
    ) { token, observation ->
        lowered.lowered.preparePolynomialExecutionPlan(
            original = source,
            providers = request.providers,
            projections = loweredProjections,
            cancellation = token,
        ).also { if (it.decline == PreparedPlanDecline.RESOURCE) observation.preparationInterrupted() }
    }.withObjective(quadratic, sense, lowered.linearObjective)
    if (stop()) return SourceRouteSelection(request, request.declined(), stop)
    val route = when (val execution = plan.execution) {
        is PreparedExecution.Polynomial -> SourceProblemRoute.Polynomial(
            plan.polynomialRequest(), PolynomialRouteForm.FACTOR_MODEL, null, request.maximize,
        )

        is PreparedExecution.NonlinearInteger -> SourceProblemRoute.IntegerPolynomial(
            NonlinearIntegerTheoryRequest(execution.source, plan),
        )

        else -> request.declined(
            if (plan.decline == PreparedPlanDecline.RESOURCE) {
                TerminationReason.BudgetExhausted
            } else {
                TerminationReason.Unsupported
            },
        )
    }
    return SourceRouteSelection(request, route, stop, factorQuadratic = lowered)
}
