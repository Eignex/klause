package com.eignex.klause.solver.pipeline.linear

import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solver.execution.NativeEvidence
import com.eignex.klause.solver.execution.SourceExecutionResult
import com.eignex.klause.solver.execution.SourceRouteExecutor
import com.eignex.klause.solver.execution.SourceRouteRun
import com.eignex.klause.solver.execution.boundTo
import com.eignex.klause.solver.execution.declined
import com.eignex.klause.solver.plan.linearWorkingPlan
import com.eignex.klause.solver.source.SourceArithmetic
import com.eignex.klause.solver.source.SourceExecutionKind
import com.eignex.klause.solver.source.SourceProblemRoute
import com.eignex.klause.solver.source.executionKind
import com.eignex.klause.solver.source.workingGapTolerance
import com.eignex.klause.util.includingStop

internal object OpenLinearRoute : SourceRouteExecutor<SourceProblemRoute.OpenTheory> {
    override fun execute(run: SourceRouteRun<SourceProblemRoute.OpenTheory>): SourceExecutionResult {
        val request = run.request
        val invocation = run.invocation
        val route = run.route
        val callbacks = run.callbacks
        val params = request.theory.boundTo(invocation)
        val bnbTuning = request.tuning.bnb
        val lpTuning = request.tuning.lp
        if (invocation.arithmetic == SourceArithmetic.NUMERICAL) {
            val effectivePresolve = (request.presolveConfig ?: route.request.presolveConfig)
                .withTuning(request.tuning.presolve)
            val prepared = route.request.withPresolve(
                effectivePresolve,
                cancellation = route.request.presolveCancellation.withAccounting(
                    if (request.presolveBudget != null) {
                        request.presolveCancellation
                    } else {
                        route.request.presolveCancellation
                    },
                ).includingStop(request.presolveCancellation).includingStop(invocation.cancellation),
                budget = request.presolveBudget ?: route.request.presolveBudget,
            )
            val result = executeNumericalOpenLinear(
                invocation, prepared, params, callbacks.onLinearIncumbent, bnbTuning, lpTuning,
            )
            return SourceExecutionResult(invocation, result.sourceAnswer(invocation), NativeEvidence.Open(result))
        }
        if (invocation.arithmetic == SourceArithmetic.UNSUPPORTED) {
            return invocation.declined(TerminationReason.Unsupported)
        }
        // Native workers own the lowered view; the linear source stays with the invocation to qualify claims.
        val native = if (invocation.linearSource == null) route.request else
            route.request.withPreparedPlan(route.preparedPlan.linearWorkingPlan(),
                requireNotNull(invocation.linearSource).workingGapTolerance())
        val result = if (invocation.executionKind == SourceExecutionKind.HEURISTIC) {
            executeSourceHeuristic(
                invocation, native.preparedPlan, params, request.cores, callbacks, request.tuning.localSearch,
                request.tuning.backtrack, lpTuning,
            )
        } else {
            val effectivePresolve = (request.presolveConfig ?: route.request.presolveConfig)
                .withTuning(request.tuning.presolve)
            val prepared = native.withPresolve(
                effectivePresolve,
                cancellation = route.request.presolveCancellation.withAccounting(
                    if (request.presolveBudget !=
                        null
                    ) {
                        request.presolveCancellation
                    } else {
                        route.request.presolveCancellation
                    },
                ).includingStop(request.presolveCancellation).includingStop(
                    invocation.cancellation),
                budget = request.presolveBudget ?: route.request.presolveBudget,
            )
            OpenTheoryPipeline.execute(
                prepared, params, invocation.request.engine, request.cores, callbacks.onLinearIncumbent,
                bnbTuning, request.tuning.localSearch, request.tuning.backtrack, lpTuning,
            )
        }
        return SourceExecutionResult(invocation, result.sourceAnswer(invocation), NativeEvidence.Open(result))
    }
}
