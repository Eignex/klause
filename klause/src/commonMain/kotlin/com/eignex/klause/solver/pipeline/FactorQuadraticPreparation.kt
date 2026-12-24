package com.eignex.klause.solver.pipeline

import com.eignex.klause.ir.ObjectiveSense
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
): SourceProblemRoute {
    val source = request.source.problem
    val boundsStop = request.boundCancellation.withPreparationStop(stop)
    val bounded = when (val result = source.probeSourceBounds(boundsStop, onLpStats)) {
        // A typed quadratic result requires its producing engine's completion certificate.
        OpenPresolveResult.Refuted -> if (request.requiresQuadraticCompletion) {
            source
        } else {
            return SourceProblemRoute.Refuted
        }

        is OpenPresolveResult.Tightened -> result.spec
    }
    if (stop()) return SourceProblemRoute.NativeFormula(null)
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
        request.quadraticObjective?.let {
            prepared.withObjective(it, if (request.maximize) ObjectiveSense.MAXIMIZE else ObjectiveSense.MINIMIZE)
        } ?: prepared.withObjective(requireNotNull(request.objective), request.maximize)
    }
    if (stop()) return SourceProblemRoute.NativeFormula(null)
    val native = when (val execution = plan.execution) {
        is PreparedExecution.Polynomial -> NativeSourceExecution.Polynomial(plan.polynomialRequest())

        is PreparedExecution.NonlinearInteger -> NativeSourceExecution.IntegerPolynomial(
            NonlinearIntegerTheoryRequest(execution.source, plan),
        )

        else -> null
    }
    if (native == null) {
        return SourceProblemRoute.NativeFormula(
            null,
            if (plan.decline == PreparedPlanDecline.RESOURCE) {
                TerminationReason.BudgetExhausted
            } else {
                TerminationReason.Unsupported
            },
        )
    }
    return SourceProblemRoute.NativeFormula(native)
}
