package com.eignex.klause.solver.pipeline.linear

import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solver.execution.SourceExecutionResult
import com.eignex.klause.solver.execution.SourceRouteRun
import com.eignex.klause.solver.execution.boundTo
import com.eignex.klause.solver.execution.declineReason
import com.eignex.klause.solver.execution.declined
import com.eignex.klause.solver.open.OpenTheoryExecution
import com.eignex.klause.solver.open.TheoryParams
import com.eignex.klause.solver.plan.PreparedSourcePlan
import com.eignex.klause.solver.plan.linearWorkingPlan
import com.eignex.klause.solver.source.SourceArithmetic
import com.eignex.klause.solver.source.SourceProblemRoute
import com.eignex.klause.solver.source.maximizeSourceObjective
import com.eignex.klause.solver.source.preparationDecline
import com.eignex.klause.solver.source.workingLinearObjective
import com.eignex.klause.solver.theory.incompleteOpenExecution
import com.eignex.klause.solver.theory.withSourceSemantics

internal fun SourceRouteRun.executeUnsupportedOpenRoute(
    route: SourceProblemRoute.UnsupportedOpen,
): SourceExecutionResult {
    if (route.preparationDecline != null) {
        invocation.declineReason(route.preparedPlan)?.let { reason ->
            return if (invocation.arithmetic == SourceArithmetic.UNSUPPORTED) {
                invocation.declined(reason)
            } else {
                val objective = invocation.request.finiteObjective(invocation.workingLinearObjective)
                val incomplete = incompleteOpenExecution(objective, reason)
                    .withSourceSemantics(invocation.source.semantics)
                incomplete.openResult(invocation)
            }
        }
    }
    if (invocation.arithmetic == SourceArithmetic.UNSUPPORTED) {
        return invocation.declined(TerminationReason.Unsupported)
    }
    return executeSourceHeuristic(
        route.preparedPlan.linearWorkingPlan(), request.theory.boundTo(invocation),
    ).openResult(invocation)
}

internal fun SourceRouteRun.executeSourceHeuristic(
    plan: PreparedSourcePlan,
    params: TheoryParams,
): OpenTheoryExecution = OpenTheoryPipeline.searchWithoutTheory(
    plan,
    params,
    invocation.request.finiteObjective(invocation.workingLinearObjective),
    invocation.request.engine,
    invocation.maximizeSourceObjective,
    request.cores,
    callbacks.onLinearIncumbent,
    request.tuning,
)
