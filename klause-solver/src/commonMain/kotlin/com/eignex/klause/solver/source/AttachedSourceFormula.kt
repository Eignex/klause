package com.eignex.klause.solver.source
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.projection.FactorProjectionProviders
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.plan.PreparedSourcePlan
import com.eignex.klause.solver.plan.default
import com.eignex.klause.solver.plan.prepareExecutionPlan
import com.eignex.klause.solver.theory.NonlinearIntegerTheoryRequest
import com.eignex.klause.solver.theory.PolynomialTheoryRequest
import com.eignex.klause.solver.theory.TranscendentalTheoryRequest
import com.eignex.klause.source.AttachedSourceFormula
import com.eignex.klause.source.SourceAttachment
import com.eignex.klause.util.ExecutionControl

internal val SourceAttachment.providers: FactorProjectionProviders
    get() = (factorProblem as? BakedProblem)?.projectionProviders ?: FactorProjectionProviders.default()

internal fun prepareNativeSource(
    request: SourceSetupRequest,
    formula: AttachedSourceFormula,
    stop: ExecutionControl,
): SourceProblemRoute {
    if (stop()) return request.declined(stopReason(stop))
    val visits = when (formula) {
        is AttachedSourceFormula.Linear -> error("linear sources prepare their source-unit execution view")
        is AttachedSourceFormula.Polynomial -> formula.problem.totalRealCount.toLong() + formula.problem.totalBoolCount
        is AttachedSourceFormula.IntegerPolynomial -> formula.problem.numericCount.toLong() + formula.problem.boolCount
        is AttachedSourceFormula.Functions -> formula.problem.numericCount.toLong() + formula.problem.boolCount
        is AttachedSourceFormula.Session -> 1L
    }
    if (stop.stoppedAfter(visits)) return request.declined(stopReason(stop))
    val route = when (formula) {
        is AttachedSourceFormula.Linear -> error("linear sources prepare their source-unit execution view")

        is AttachedSourceFormula.Polynomial -> SourceProblemRoute.Polynomial(
            PolynomialTheoryRequest(
                formula.problem,
                formula.problem.prepareExecutionPlan(request.source.settings, stop).bindObjective(request),
            ),
            PolynomialRouteForm.ATTACHED_FORMULA,
            request.objective,
            request.maximize,
        )

        is AttachedSourceFormula.IntegerPolynomial -> {
            val plan = formula.problem.prepareExecutionPlan(stop)
                ?: return request.declined(stopReason(stop))
            SourceProblemRoute.IntegerPolynomial(
                NonlinearIntegerTheoryRequest(
                    formula.problem,
                    plan.bindObjective(request),
                ),
            )
        }

        is AttachedSourceFormula.Functions -> SourceProblemRoute.Functions(
            TranscendentalTheoryRequest(formula.problem,
                formula.problem.prepareExecutionPlan(request.providers, stop).bindObjective(request)),
        )

        is AttachedSourceFormula.Session -> if (request.objective != null || request.quadraticObjective != null) {
            request.declined(TerminationReason.Unsupported, "native session route supports only its embedded objective")
        } else {
            SourceProblemRoute.NativeSession(formula.session)
        }
    }
    return if (stop()) request.declined(stopReason(stop)) else route
}

internal fun PreparedSourcePlan.bindObjective(
    request: SourceSetupRequest,
    workingLinearObjective: LinearObjective? = null,
): PreparedSourcePlan = when {
    request.quadraticObjective != null -> withObjective(
        request.quadraticObjective,
        if (request.maximize) ObjectiveSense.MAXIMIZE else ObjectiveSense.MINIMIZE,
        workingLinearObjective,
    )

    request.objective != null -> withObjective(request.objective, request.maximize)

    else -> this
}
