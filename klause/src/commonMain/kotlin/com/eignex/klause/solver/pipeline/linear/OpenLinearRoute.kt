package com.eignex.klause.solver.pipeline.linear

import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solver.execution.NativeEvidence
import com.eignex.klause.solver.execution.SourceExecutionResult
import com.eignex.klause.solver.execution.SourceRouteExecutor
import com.eignex.klause.solver.execution.SourceRouteRun
import com.eignex.klause.solver.execution.boundTo
import com.eignex.klause.solver.execution.declined
import com.eignex.klause.solver.open.OpenTheoryExecution
import com.eignex.klause.solver.open.OpenTheoryRequest
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.plan.linearWorkingPlan
import com.eignex.klause.solver.source.SourceArithmetic
import com.eignex.klause.solver.source.SourceExecutionKind
import com.eignex.klause.solver.source.SourceProblemRoute
import com.eignex.klause.solver.source.executionKind
import com.eignex.klause.solver.source.solveArms
import com.eignex.klause.solver.source.workingGapTolerance
import com.eignex.klause.util.includingStop

internal object OpenLinearRoute : SourceRouteExecutor<SourceProblemRoute.OpenTheory> {
    override fun execute(run: SourceRouteRun<SourceProblemRoute.OpenTheory>): SourceExecutionResult {
        val request = run.request
        val invocation = run.invocation
        val route = run.route
        val callbacks = run.callbacks
        val params = request.theory.boundTo(invocation)
        if (invocation.arithmetic == SourceArithmetic.NUMERICAL) {
            val result = executeNumericalOpenLinear(
                invocation, route.request.presolvedFor(run), params, callbacks.onLinearIncumbent, request.tuning,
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
        val mixed = invocation.request.engine == FiniteEngine.MIXED
        val sourceArms = if (request.sourceArm && mixed) invocation.solveArms else emptyList()
        val executed = if (invocation.executionKind == SourceExecutionKind.HEURISTIC) {
            executeSourceHeuristic(
                invocation, native.preparedPlan, params, request.cores, callbacks, request.tuning,
            )
        } else {
            OpenTheoryPipeline.execute(
                native.presolvedFor(run), params, invocation.request.engine, request.cores, callbacks.onLinearIncumbent,
                request.tuning, sourceArms,
            )
        }
        val linear = invocation.linearSource
        val result = if (linear != null && executed is OpenTheoryExecution.Optimize &&
            executed.evidence.recessionDirection != null
        ) {
            val rawDir = checkNotNull(executed.evidence.recessionDirection)
            val mapped = linear.view.sourceDirection(rawDir, linear.view.model.numRealVars)
            OpenTheoryExecution.Optimize(
                executed.result,
                executed.evidence.copy(recessionDirection = mapped),
                executed.semantics,
            )
        } else {
            executed
        }
        return SourceExecutionResult(invocation, result.sourceAnswer(invocation), NativeEvidence.Open(result))
    }

    private fun OpenTheoryRequest.presolvedFor(run: SourceRouteRun<SourceProblemRoute.OpenTheory>): OpenTheoryRequest {
        val request = run.request
        val budget = request.presolveBudget
        return withPresolve(
            (request.presolveConfig ?: presolveConfig).withTuning(request.tuning.presolve)
                .withMatrixLanes(request.cores),
            cancellation = presolveCancellation
                .withAccounting(if (budget != null) request.presolveCancellation else presolveCancellation)
                .includingStop(request.presolveCancellation)
                .includingStop(run.invocation.cancellation),
            budget = budget ?: presolveBudget,
        )
    }
}
