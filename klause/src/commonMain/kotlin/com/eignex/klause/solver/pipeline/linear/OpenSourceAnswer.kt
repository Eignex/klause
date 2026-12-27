package com.eignex.klause.solver.pipeline.linear

import com.eignex.klause.evidence.SourceClaim
import com.eignex.klause.evidence.SourceValue
import com.eignex.klause.result.LinearOptimizationResult
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.execution.SourceAnswer
import com.eignex.klause.solver.execution.SourceBound
import com.eignex.klause.solver.execution.sourceAnswer
import com.eignex.klause.solver.execution.sourceUnits
import com.eignex.klause.solver.execution.sourceValue
import com.eignex.klause.solver.open.OpenTheoryAssignment
import com.eignex.klause.solver.open.OpenTheoryExecution
import com.eignex.klause.solver.open.OpenTheoryOptimum
import com.eignex.klause.solver.source.PreparedSourceInvocation
import com.eignex.klause.solver.source.workingLinearObjective

// The answer of an open execution whose optimum holds minimized working values. Its linear result and its publication
// keep the source direction.
internal fun OpenTheoryExecution.sourceAnswer(invocation: PreparedSourceInvocation): SourceAnswer = when (this) {
    is OpenTheoryExecution.Satisfy -> result.sourceAnswer()
    is OpenTheoryExecution.Optimize -> when (val optimum = result) {
        is OpenTheoryOptimum.Optimal -> SourceAnswer.Optimal(
            optimum.assignment,
            optimum.linearResult?.provedOptimum(invocation) ?: invocation.sourceValue(optimum.value),
            optimum.gapBound?.let {
                val claim = optimum.linearResult?.bound?.claim as? SourceClaim.Bound
                SourceBound(invocation.sourceValue(it), strict = claim?.strict == true)
            },
        )
        is OpenTheoryOptimum.ExactOptimal -> SourceAnswer.Optimal(optimum.assignment, optimum.value)
        is OpenTheoryOptimum.Infeasible -> SourceAnswer.Infeasible
        is OpenTheoryOptimum.Unbounded ->
            SourceAnswer.Unbounded(optimum.witness, invocation.sourceValue(optimum.value))
        is OpenTheoryOptimum.Bounded -> optimum.linearResult?.unattained(invocation)
            ?: evidence.limitBound?.let { bound ->
                optimum.incumbent?.let { point ->
                    val value = optimum.value?.let(invocation::sourceValue) ?: acceptedIncumbent?.value
                    value?.let {
                        SourceAnswer.Limit(point, it, SourceBound(invocation.sourceValue(bound), strict = true))
                    }
                }
            }
            ?: unfinished(invocation, optimum)
    }
}

// The value an exact linear proof closed on, read from the claim rather than from the point beside it.
private fun LinearOptimizationResult.provedOptimum(invocation: PreparedSourceInvocation): SourceValue? =
    (terminal?.claim as? SourceClaim.Optimal)?.takeUnless { gapClosed }?.let { invocation.sourceValueOf(it.value) }

// A linear result that completed without an attained optimum reaches the open optimum as a bounded one.
private fun LinearOptimizationResult.unattained(invocation: PreparedSourceInvocation): SourceAnswer? {
    val claim = terminal?.claim
    val base = when (claim) {
        is SourceClaim.Limit -> incumbent ?: claim.sample
        is SourceClaim.Unbounded -> claim.sample
        else -> return null
    }
    val value = invocation.pointValue(base) ?: return null
    val point = OpenTheoryAssignment.Sampled(base)
    return if (claim is SourceClaim.Limit) {
        SourceAnswer.Limit(point, value, SourceBound(invocation.sourceValueOf(claim.value), strict = true))
    } else SourceAnswer.Unbounded(point, value)
}

private fun OpenTheoryExecution.Optimize.unfinished(
    invocation: PreparedSourceInvocation,
    optimum: OpenTheoryOptimum.Bounded,
): SourceAnswer {
    val claim = optimum.linearResult?.bound?.claim as? SourceClaim.Bound
    val bound = evidence.componentBound?.let { SourceBound(invocation.sourceValue(it), strict = false) }
        ?: claim?.let { SourceBound(invocation.sourceValueOf(it.value), it.strict) }
    val point = optimum.incumbent ?: return SourceAnswer.Undecided(bound)
    // Only the publication holds a value without a rational form.
    val value = optimum.value?.let(invocation::sourceValue) ?: acceptedIncumbent?.value
        ?: return SourceAnswer.Satisfied(point, bound)
    return SourceAnswer.Incumbent(point, value, bound)
}

private fun PreparedSourceInvocation.pointValue(sample: Sample): SourceValue? =
    workingLinearObjective?.evaluateExact(sample)?.let { SourceValue.Rational(sourceUnits(it)) }

// A value already in source direction, in the source's units.
private fun PreparedSourceInvocation.sourceValueOf(value: SourceValue): SourceValue =
    if (value is SourceValue.Rational) SourceValue.Rational(sourceUnits(value.value)) else value
