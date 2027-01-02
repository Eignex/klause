package com.eignex.klause.solver.pipeline.linear

import com.eignex.klause.solver.execution.NativeEvidence
import com.eignex.klause.solver.execution.RouteWork
import com.eignex.klause.solver.execution.SourceAnswer
import com.eignex.klause.solver.execution.SourceBound
import com.eignex.klause.solver.execution.SourceExecutionResult
import com.eignex.klause.solver.execution.sourceAnswer
import com.eignex.klause.solver.execution.sourceValue
import com.eignex.klause.solver.open.OpenTheoryExecution
import com.eignex.klause.solver.open.OpenTheoryOptimum
import com.eignex.klause.solver.source.PreparedSourceInvocation

internal fun OpenTheoryExecution.openResult(
    invocation: PreparedSourceInvocation,
    work: RouteWork? = null,
): SourceExecutionResult = SourceExecutionResult(invocation, sourceAnswer(invocation), NativeEvidence.Open(this), work)

// The answer of an open execution whose optimum holds minimized working values. Its publication keeps the source
// direction.
internal fun OpenTheoryExecution.sourceAnswer(invocation: PreparedSourceInvocation): SourceAnswer = when (this) {
    is OpenTheoryExecution.Satisfy -> result.sourceAnswer()
    is OpenTheoryExecution.Optimize -> when (val optimum = result) {
        is OpenTheoryOptimum.Optimal -> SourceAnswer.Optimal(
            optimum.assignment,
            invocation.sourceValue(optimum.value),
            optimum.gapBound?.let { SourceBound(invocation.sourceValue(it), strict = false) },
        )
        is OpenTheoryOptimum.ExactOptimal -> SourceAnswer.Optimal(optimum.assignment, optimum.value)
        is OpenTheoryOptimum.Infeasible -> SourceAnswer.Infeasible
        is OpenTheoryOptimum.Unbounded ->
            SourceAnswer.Unbounded(optimum.witness, invocation.sourceValue(optimum.value))
        is OpenTheoryOptimum.Bounded -> evidence.limitBound?.let { bound ->
            optimum.incumbent?.let { point ->
                val value = optimum.value?.let(invocation::sourceValue) ?: acceptedIncumbent?.value
                value?.let {
                    SourceAnswer.Limit(point, it, SourceBound(invocation.sourceValue(bound), strict = true))
                }
            }
        } ?: unfinished(invocation, optimum)
    }
}

private fun OpenTheoryExecution.Optimize.unfinished(
    invocation: PreparedSourceInvocation,
    optimum: OpenTheoryOptimum.Bounded,
): SourceAnswer {
    val bound = evidence.componentBound?.let { SourceBound(invocation.sourceValue(it), strict = false) }
    val point = optimum.incumbent ?: return SourceAnswer.Undecided(bound)
    // Only the publication holds a value without a rational form.
    val value = optimum.value?.let(invocation::sourceValue) ?: acceptedIncumbent?.value
        ?: return SourceAnswer.Satisfied(point, bound)
    return SourceAnswer.Incumbent(point, value, bound)
}
