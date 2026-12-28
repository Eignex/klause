package com.eignex.klause.solver.pipeline.finite

import com.eignex.klause.config.PipelineConfigException
import com.eignex.klause.evidence.SourceClaim
import com.eignex.klause.evidence.SourceValue
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.execution.FiniteSolveCallbacks
import com.eignex.klause.solver.execution.FiniteSolveOutcome
import com.eignex.klause.solver.execution.FiniteSolveResult
import com.eignex.klause.solver.execution.FiniteSolveVerdict
import com.eignex.klause.solver.execution.NativeEvidence
import com.eignex.klause.solver.execution.SourceAnswer
import com.eignex.klause.solver.execution.SourceBound
import com.eignex.klause.solver.execution.SourceExecutionResult
import com.eignex.klause.solver.execution.SourceRouteExecutor
import com.eignex.klause.solver.execution.SourceRouteRun
import com.eignex.klause.solver.execution.boundTo
import com.eignex.klause.solver.execution.sourceUnits
import com.eignex.klause.solver.execution.sourceValue
import com.eignex.klause.solver.objective.evaluateCost
import com.eignex.klause.solver.open.OpenTheoryAssignment
import com.eignex.klause.solver.plan.ExecutionOperation
import com.eignex.klause.solver.source.PreparedSourceInvocation
import com.eignex.klause.solver.source.SourceProblemRoute
import com.eignex.klause.solver.source.requestsFiniteNumericalCompanions
import com.eignex.klause.solver.source.requestsNumericalJointRepair
import com.eignex.klause.solver.source.workingLinearObjective
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction

internal object FiniteRoute : SourceRouteExecutor<SourceProblemRoute.Finite> {
    override fun execute(run: SourceRouteRun<SourceProblemRoute.Finite>): SourceExecutionResult {
        val request = run.request
        val invocation = run.invocation
        val callbacks = run.callbacks
        val shape = invocation.finiteShape()
        val finite = request.finiteRequest?.invoke(shape)
            ?: throw PipelineConfigException("finite source execution requires its typed finite controls")
        require(finite.shape === shape) { "finite execution belongs to a different source invocation" }
        invocation.requireFiniteExecution(finite.shape, finite.engine, finite.operation)
        require(request.observers.onRootPoint == null || (finite.cores == 1 && !finite.prepareOnly)) {
            "root point observation requires a single-core finite solve"
        }
        run.onScope?.invoke(
            finite.cancellation or ExecutionControl { finite.deadlineExceeded() },
            finite.toleranceCheck == null,
        )
        // A portfolio streams its satisfying point without repeating it in the outcome.
        var streamed: Sample? = null
        val observed = FiniteSolveCallbacks(
            { sample ->
                streamed = sample
                callbacks.finite.onSample(sample)
            },
            callbacks.finite.onImprovement,
        )
        val result = FinitePipeline.solve(finite, observed, finite.lpSolveContext,
            if (invocation.requestsFiniteNumericalCompanions || invocation.requestsNumericalJointRepair) {
                request.theory.boundTo(invocation)
            } else null,
            request.observers.onLpQuery, request.observers.onGuidance, request.observers.onJointRepair,
            request.observers.onSession, request.observers.onRootPoint)
        val answer = result.sourceAnswer(invocation, streamed)
        return SourceExecutionResult(invocation, answer, NativeEvidence.Finite(result))
    }
}

private fun FiniteSolveResult.sourceAnswer(invocation: PreparedSourceInvocation, streamed: Sample?): SourceAnswer {
    val completed = outcome as? FiniteSolveOutcome.Completed ?: return SourceAnswer.Prepared
    if (completed.verdict == FiniteSolveVerdict.UNSAT) return SourceAnswer.Infeasible
    if (invocation.operation != ExecutionOperation.OPTIMIZE) {
        val sample = completed.bestSample ?: streamed
        // An enumeration that stops early has points without having found them all.
        val satisfied = completed.verdict in setOf(FiniteSolveVerdict.SAT, FiniteSolveVerdict.BEST_FOUND)
        return if (satisfied && sample != null) {
            SourceAnswer.Satisfied(OpenTheoryAssignment.Sampled(sample))
        } else SourceAnswer.Undecided()
    }
    val bound = evidence.componentBound?.let { SourceBound(invocation.sourceValue(it), strict = false) }
        ?: evidence.nativeObjectiveBound?.let {
            SourceBound(invocation.sourceValue(it.value), (it.evidence.claim as? SourceClaim.Bound)?.strict == true)
        }
    val sample = completed.bestSample ?: return SourceAnswer.Undecided(bound)
    val point = OpenTheoryAssignment.Sampled(sample)
    if (invocation.request.callerObjective != null) {
        return SourceAnswer.Scored(point, optimal = completed.verdict == FiniteSolveVerdict.OPTIMAL)
    }
    val value = invocation.finiteObjectiveValue(sample)?.let { SourceValue.Rational(it) }
        ?: return SourceAnswer.Satisfied(point, bound)
    return when (completed.verdict) {
        FiniteSolveVerdict.OPTIMAL -> SourceAnswer.Optimal(point, value,
            completed.gapBound?.let { SourceBound(invocation.sourceValue(it), strict = false) })
        FiniteSolveVerdict.UNBOUNDED -> SourceAnswer.Unbounded(point, value)
        else -> SourceAnswer.Incumbent(point, value, bound)
    }
}

// The finite engines minimize a normalized objective in binary64, so the point is evaluated on the source's own.
private fun PreparedSourceInvocation.finiteObjectiveValue(sample: Sample): BigFraction? =
    exactObjectiveValue?.invoke(sample)
        ?: source.weightedClauses?.evaluateCost(sample)
        ?: workingLinearObjective?.evaluateExact(sample)?.let(::sourceUnits)
