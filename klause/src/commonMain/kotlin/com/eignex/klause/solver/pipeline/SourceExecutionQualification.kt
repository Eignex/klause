package com.eignex.klause.solver.pipeline

import com.eignex.klause.solver.execution.FiniteSolveCallbacks
import com.eignex.klause.solver.execution.LinearSourceConclusion
import com.eignex.klause.solver.execution.SourceAnswer
import com.eignex.klause.solver.execution.SourceBound
import com.eignex.klause.solver.execution.SourceExecutionCallbacks
import com.eignex.klause.solver.execution.SourceExecutionResult
import com.eignex.klause.solver.execution.SourceWitnessPublication
import com.eignex.klause.solver.execution.point
import com.eignex.klause.solver.open.OpenTheoryExecution
import com.eignex.klause.solver.open.OpenTheoryOptimum
import com.eignex.klause.solver.open.OpenTheoryResult
import com.eignex.klause.solver.open.QuadraticIncumbentPublication
import com.eignex.klause.solver.open.SourceIncumbentPublication
import com.eignex.klause.solver.result.QuadraticOptimizationResult

internal fun SourceWitnessPublication.callbacks(original: SourceExecutionCallbacks): SourceExecutionCallbacks {
    val finite = FiniteSolveCallbacks(
        { sample -> if (accept(sample)) original.finite.onSample(sample) },
        { improvement -> if (accept(improvement.sample)) original.finite.onImprovement(improvement) },
    )
    val linear: (SourceIncumbentPublication) -> Unit = { publication ->
        if (accept(publication.sample)) original.onLinearIncumbent?.invoke(publication)
    }
    val quadratic: (QuadraticIncumbentPublication) -> Unit = { publication ->
        if (accept(publication.incumbent.sample)) original.onQuadraticIncumbent?.invoke(publication)
    }
    return original.onLinearSourceIncumbent?.let {
        SourceExecutionCallbacks(it, finite, linear, quadratic)
    } ?: SourceExecutionCallbacks(finite, linear, quadratic)
}

internal fun SourceWitnessPublication.qualify(result: SourceExecutionResult): SourceExecutionResult {
    when (result) {
        is SourceExecutionResult.Linear ->
            (result.result as? OpenTheoryExecution.Optimize)?.acceptedIncumbent?.sample?.let(::accept)
        is SourceExecutionResult.Quadratic -> result.result.acceptedIncumbent?.incumbent?.sample?.let(::accept)
        else -> Unit
    }
    result.answer.point?.let { accept(it) }
    return if (failed) withhold(result).also {
        it.preparationStats = result.preparationStats
    } else result
}

private fun SourceWitnessPublication.withhold(result: SourceExecutionResult): SourceExecutionResult {
    fun unknown(verdict: OpenTheoryResult) = OpenTheoryResult.Unknown(reason, verdict.stats, verdict.semantics)
    val answer = result.answer.weakenedTo(LinearSourceConclusion.UNKNOWN)
    return when (result) {
        is SourceExecutionResult.Linear -> SourceExecutionResult.Linear(result.invocation,
            when (val execution = result.result) {
                is OpenTheoryExecution.Satisfy -> OpenTheoryExecution.Satisfy(unknown(execution.result))
                is OpenTheoryExecution.Optimize -> OpenTheoryExecution.Optimize(OpenTheoryOptimum.Bounded(
                    null, null, reason, execution.result.stats, semantics = execution.semantics,
                ))
            }, answer)
        is SourceExecutionResult.Polynomial -> SourceExecutionResult.Polynomial(result.invocation,
            result.result.copy(result = unknown(result.result.result)), answer)
        is SourceExecutionResult.Transcendental -> SourceExecutionResult.Transcendental(result.invocation,
            result.result.copy(result = unknown(result.result.result)), answer)
        is SourceExecutionResult.Quadratic -> SourceExecutionResult.Quadratic(result.invocation,
            result.result.copy(result = QuadraticOptimizationResult.Unknown(null, reason,
                result.result.result.sense, result.result.result.stats)), answer)
        else -> SourceExecutionResult.Declined(result.invocation, reason)
    }
}

// A route's answer restated so that it claims no more than the dispatcher concluded. Its claim stands exactly when
// `conclusion` confirms the kind, and carries over to the point the dispatcher holds, which can be an earlier one of
// equal value. Otherwise `accepted` stands, the dispatcher's own point, checked value and qualified bound, so a value
// the point contradicts is never published. A limit or a ray can be proved without an accepted point.
internal fun SourceAnswer.weakenedTo(
    conclusion: LinearSourceConclusion,
    accepted: SourceAnswer = SourceAnswer.Undecided(),
    gapBound: SourceBound? = null,
): SourceAnswer {
    val incumbent = accepted as? SourceAnswer.Incumbent
    return when (this) {
        SourceAnswer.Prepared -> this
        SourceAnswer.Infeasible -> if (conclusion == LinearSourceConclusion.UNSATISFIABLE) this else accepted
        is SourceAnswer.Optimal -> if (conclusion == LinearSourceConclusion.OPTIMAL && incumbent != null) {
            SourceAnswer.Optimal(incumbent.point, incumbent.value, gapBound)
        } else accepted
        is SourceAnswer.Limit -> if (conclusion == LinearSourceConclusion.LIMIT) {
            incumbent?.let { copy(point = it.point, value = it.value) } ?: this
        } else accepted
        is SourceAnswer.Unbounded -> if (conclusion == LinearSourceConclusion.UNBOUNDED) {
            incumbent?.let { SourceAnswer.Unbounded(it.point, it.value) } ?: this
        } else accepted
        is SourceAnswer.Scored -> if (accepted is SourceAnswer.Satisfied) {
            SourceAnswer.Scored(accepted.point, optimal && conclusion == LinearSourceConclusion.OPTIMAL)
        } else accepted
        is SourceAnswer.Satisfied, is SourceAnswer.Incumbent, is SourceAnswer.Undecided -> accepted
    }
}
