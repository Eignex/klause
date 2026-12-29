package com.eignex.klause.solver.pipeline.finite

import com.eignex.klause.engine.inSourceOrder
import com.eignex.klause.ir.BooleanSourceLayout
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solution.NumberedBooleanScope
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.execution.FiniteSolveCallbacks
import com.eignex.klause.solver.execution.FiniteSolveImprovement
import com.eignex.klause.solver.execution.FiniteSolveOutcome
import com.eignex.klause.solver.execution.FiniteSolveRequest
import com.eignex.klause.solver.execution.FiniteSolveResult
import com.eignex.klause.solver.execution.FiniteSolveVerdict
import com.eignex.klause.solver.execution.SourceFiniteControls
import com.eignex.klause.solver.plan.ExecutionOperation
import com.eignex.klause.util.ExecutionControl

internal fun FiniteSolveRequest.numberedExecution(stop: ExecutionControl): NumberedExecution? {
    val source = shape.sourceInvocation?.source?.factorProblem ?: shape.problem
    return source.sourceLayout?.let { NumberedExecution(it, this, stop) }
}

// Keep search, reconstruction and objective bounds in compact coordinates. A source
// enumeration emits the independent completions of each reconstructed point lazily.
internal class NumberedExecution(
    layout: BooleanSourceLayout,
    private val request: FiniteSolveRequest,
    stop: ExecutionControl,
) {
    val scope = NumberedBooleanScope(layout, when (val controls = request.sourceControls) {
        is SourceFiniteControls.Backtrack -> controls.params.assumptions
        is SourceFiniteControls.LocalSearch -> controls.params.assumptions
        null -> Assumptions.None
    })
    private val enumerate = request.operation == ExecutionOperation.ENUMERATE
    private val cancellation = stop or ExecutionControl { request.deadlineExceeded() }
    private var emitted = 0L
    private var interrupted = false

    val controls: SourceFiniteControls? = when (val source = request.sourceControls) {
        is SourceFiniteControls.Backtrack ->
            SourceFiniteControls.Backtrack(source.params.copy(
                assumptions = scope.compact,
                improvedSolutionSink = source.params.improvedSolutionSink?.let { sink ->
                    { point, score -> sink(scope.lift(point), score) }
                },
            ))
        is SourceFiniteControls.LocalSearch ->
            SourceFiniteControls.LocalSearch(source.params.copy(assumptions = scope.compact))
        null -> null
    }

    // One engine point covers 2^free source models. Round the cap up to a whole engine point.
    val solutionCap: Long? = request.solutionCap?.let { cap ->
        when {
            !enumerate || cap <= 1 -> cap
            scope.free >= Long.SIZE_BITS - 1 -> 1L
            else -> ((cap - 1) ushr scope.free) + 1
        }
    }

    fun publish(callbacks: FiniteSolveCallbacks): FiniteSolveCallbacks = FiniteSolveCallbacks(
        { sample ->
            if (enumerate) emit(sample, callbacks) else callbacks.onSample(scope.lift(sample))
        },
        { improvement ->
            callbacks.onImprovement(
                FiniteSolveImprovement(
                    scope.lift(improvement.sample), improvement.workerLabel,
                    improvement.elapsedMs, improvement.objective,
                ),
            )
        },
    )

    private fun emit(sample: Sample, callbacks: FiniteSolveCallbacks) {
        val limit = request.solutionCap ?: Long.MAX_VALUE
        if (emitted >= limit) return
        for (point in scope.enumerate(sample, cancellation)) {
            callbacks.onSample(point)
            if (++emitted >= limit) return
        }
        if (cancellation()) interrupted = true
    }

    fun lift(result: FiniteSolveResult): FiniteSolveResult {
        val outcome = result.outcome as? FiniteSolveOutcome.Completed ?: return result
        val sample = outcome.bestSample?.let(scope::lift)
        val mapped = if (enumerate) {
            val verdict = when {
                !interrupted -> outcome.verdict
                emitted > 0L -> FiniteSolveVerdict.BEST_FOUND
                else -> FiniteSolveVerdict.UNKNOWN
            }
            val reason = when {
                !interrupted -> outcome.terminationReason
                request.deadlineExceeded() -> TerminationReason.Timeout
                else -> TerminationReason.Cancelled
            }
            FiniteSolveOutcome.Completed(verdict, outcome.stats, emitted, sample, outcome.elapsedMs)
                .withTerminationReason(reason)
        } else outcome.revised(bestSample = sample)
        return FiniteSolveResult(
            result.preparation, result.preparationElapsed, mapped,
            result.evidence.copy(
                nativeSourceResult = result.evidence.nativeSourceResult?.inSourceOrder(scope),
                nativeSourceMinimum = result.evidence.nativeSourceMinimum?.inSourceOrder(scope),
            ),
        )
    }
}
