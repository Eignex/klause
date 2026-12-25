package com.eignex.klause.solver.pipeline.linear

import com.eignex.klause.backtrack.BacktrackTuning
import com.eignex.klause.localsearch.LocalSearchTuning
import com.eignex.klause.lp.engine.LpEngineTuning
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solver.execution.NativeEvidence
import com.eignex.klause.solver.execution.SourceExecutionCallbacks
import com.eignex.klause.solver.execution.SourceExecutionResult
import com.eignex.klause.solver.execution.SourceRouteExecutor
import com.eignex.klause.solver.execution.SourceRouteRun
import com.eignex.klause.solver.execution.boundTo
import com.eignex.klause.solver.execution.declineReason
import com.eignex.klause.solver.execution.declined
import com.eignex.klause.solver.open.OpenTheoryExecution
import com.eignex.klause.solver.open.TheoryParams
import com.eignex.klause.solver.open.incompleteOpenExecution
import com.eignex.klause.solver.open.withSourceSemantics
import com.eignex.klause.solver.plan.PreparedSourcePlan
import com.eignex.klause.solver.plan.linearWorkingPlan
import com.eignex.klause.solver.source.PreparedSourceInvocation
import com.eignex.klause.solver.source.SourceArithmetic
import com.eignex.klause.solver.source.SourceProblemRoute
import com.eignex.klause.solver.source.maximizeSourceObjective
import com.eignex.klause.solver.source.preparationDecline
import com.eignex.klause.solver.source.workingLinearObjective

internal object UnsupportedOpenRoute : SourceRouteExecutor<SourceProblemRoute.UnsupportedOpen> {
    override fun execute(run: SourceRouteRun<SourceProblemRoute.UnsupportedOpen>): SourceExecutionResult {
        val request = run.request
        val invocation = run.invocation
        val route = run.route
        if (route.preparationDecline != null) {
            invocation.declineReason(route.preparedPlan)?.let { reason ->
                return if (invocation.arithmetic == SourceArithmetic.UNSUPPORTED) {
                    invocation.declined(reason)
                } else {
                    val objective = invocation.request.finiteObjective(invocation.workingLinearObjective)
                    val incomplete = incompleteOpenExecution(objective, reason)
                        .withSourceSemantics(invocation.source.semantics)
                    val answer = incomplete.sourceAnswer(invocation)
                    SourceExecutionResult(invocation, answer, NativeEvidence.Open(incomplete))
                }
            }
        }
        if (invocation.arithmetic == SourceArithmetic.UNSUPPORTED) {
            return invocation.declined(TerminationReason.Unsupported)
        }
        val result = executeSourceHeuristic(
            invocation,
            route.preparedPlan.linearWorkingPlan(),
            request.theory.boundTo(invocation),
            request.cores,
            run.callbacks,
            request.tuning.localSearch,
            request.tuning.backtrack,
            request.tuning.lpEngine,
        )
        return SourceExecutionResult(invocation, result.sourceAnswer(invocation), NativeEvidence.Open(result))
    }
}

internal fun executeSourceHeuristic(
    invocation: PreparedSourceInvocation,
    plan: PreparedSourcePlan,
    params: TheoryParams,
    cores: Int,
    callbacks: SourceExecutionCallbacks,
    localSearchTuning: LocalSearchTuning = LocalSearchTuning.DEFAULT,
    backtrackTuning: BacktrackTuning = BacktrackTuning.DEFAULT,
    lpEngineTuning: LpEngineTuning = LpEngineTuning.DEFAULT,
): OpenTheoryExecution = OpenTheoryPipeline.searchWithoutTheory(
    plan,
    params,
    invocation.request.finiteObjective(invocation.workingLinearObjective),
    invocation.request.engine,
    invocation.maximizeSourceObjective,
    cores,
    callbacks.onLinearIncumbent,
    localSearchTuning,
    backtrackTuning,
    lpEngineTuning,
)
