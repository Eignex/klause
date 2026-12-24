package com.eignex.klause.solver.pipeline

import com.eignex.klause.solver.execution.FiniteSolveCallbacks
import com.eignex.klause.solver.execution.LinearSourceConclusion
import com.eignex.klause.solver.execution.NativeEvidence
import com.eignex.klause.solver.execution.RouteWork
import com.eignex.klause.solver.execution.SourceAnswer
import com.eignex.klause.solver.execution.SourceBound
import com.eignex.klause.solver.execution.SourceExecutionCallbacks
import com.eignex.klause.solver.execution.SourceExecutionResult
import com.eignex.klause.solver.execution.SourceWitnessPublication
import com.eignex.klause.solver.execution.point
import com.eignex.klause.solver.open.OpenTheoryExecution
import com.eignex.klause.solver.open.OpenTheoryOptimum
import com.eignex.klause.solver.open.OpenTheoryResult
import com.eignex.klause.solver.open.PolynomialTheoryExecution
import com.eignex.klause.solver.open.QuadraticIncumbentPublication
import com.eignex.klause.solver.open.SourceIncumbentPublication
import com.eignex.klause.solver.open.TranscendentalTheoryExecution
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
    when (val evidence = result.evidence) {
        // A function optimization checked its points as it published them.
        is NativeEvidence.Open -> (evidence.execution as? OpenTheoryExecution.Optimize)
            ?.takeIf { result.work == null }?.acceptedIncumbent?.sample?.let(::accept)
        is NativeEvidence.Quadratic -> evidence.execution.acceptedIncumbent?.incumbent?.sample?.let(::accept)
        is NativeEvidence.Preparation, is NativeEvidence.Finite, null -> Unit
    }
    result.answer.point?.let { accept(it) }
    return if (failed) withhold(result).also {
        it.preparationStats = result.preparationStats
    } else result
}

private fun SourceWitnessPublication.withhold(result: SourceExecutionResult): SourceExecutionResult {
    val invocation = result.invocation
    val answer = result.answer.weakenedTo(LinearSourceConclusion.UNKNOWN)
    return when (val evidence = result.evidence) {
        is NativeEvidence.Open -> when (val execution = evidence.execution) {
            is OpenTheoryExecution.Satisfy -> {
                val verdict = OpenTheoryResult.Unknown(reason, execution.result.stats, execution.result.semantics)
                when (val work = result.work) {
                    null -> SourceExecutionResult.Linear(invocation, OpenTheoryExecution.Satisfy(verdict), answer)
                    is RouteWork.Polynomial -> SourceExecutionResult.Polynomial(invocation, PolynomialTheoryExecution(
                        verdict, work.stats, work.resource, work.nativeWorkScope, work.nativeResource,
                    ), answer)
                    is RouteWork.Transcendental -> SourceExecutionResult.Transcendental(invocation,
                        TranscendentalTheoryExecution(verdict, work.workSpent, work.representationDeclined), answer)
                }
            }
            is OpenTheoryExecution.Optimize -> when (result.work) {
                null -> SourceExecutionResult.Linear(invocation, OpenTheoryExecution.Optimize(OpenTheoryOptimum.Bounded(
                    null, null, reason, execution.result.stats, semantics = execution.semantics,
                )), answer)
                is RouteWork.Polynomial, is RouteWork.Transcendental ->
                    SourceExecutionResult.Declined(invocation, reason)
            }
        }
        is NativeEvidence.Quadratic -> SourceExecutionResult.Quadratic(invocation, evidence.execution.copy(
            result = evidence.execution.result.let {
                QuadraticOptimizationResult.Unknown(null, reason, it.sense, it.stats)
            },
        ), answer)
        is NativeEvidence.Preparation, is NativeEvidence.Finite, null ->
            SourceExecutionResult.Declined(invocation, reason)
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
