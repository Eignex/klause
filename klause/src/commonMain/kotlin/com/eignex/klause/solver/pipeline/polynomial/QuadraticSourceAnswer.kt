package com.eignex.klause.solver.pipeline.polynomial

import com.eignex.klause.arithmetic.polynomial.AlgebraicArithmetic
import com.eignex.klause.evidence.SourceValue
import com.eignex.klause.solver.execution.SourceAnswer
import com.eignex.klause.solver.execution.SourceBound
import com.eignex.klause.solver.execution.sourceUnits
import com.eignex.klause.solver.open.OpenTheoryAssignment
import com.eignex.klause.solver.result.QuadraticIncumbent
import com.eignex.klause.solver.result.QuadraticObjectiveBound
import com.eignex.klause.solver.result.QuadraticOptimizationResult
import com.eignex.klause.solver.source.PreparedSourceInvocation
import com.eignex.klause.util.AlgebraicReal
import com.eignex.util.numbers.BigFraction

// Quadratic results keep the source direction throughout, so only the working scale is removed.
internal fun QuadraticOptimizationResult.sourceAnswer(invocation: PreparedSourceInvocation): SourceAnswer {
    val unit = invocation.sourceUnits(BigFraction.ONE)
    fun value(working: AlgebraicReal): SourceValue = SourceValue.Algebraic(
        if (unit == BigFraction.ONE) working
        else AlgebraicArithmetic().let { it.multiply(working, it.rational(unit)) },
    )
    fun stated(proved: QuadraticObjectiveBound) = SourceBound(value(proved.value), proved.strict)
    fun point(incumbent: QuadraticIncumbent) = OpenTheoryAssignment.Sampled(incumbent.sample)
    return when (this) {
        is QuadraticOptimizationResult.Optimal ->
            if (gapClosed) SourceAnswer.Optimal(point(incumbent), value(incumbent.value), stated(bound))
            else SourceAnswer.Optimal(point(incumbent), value(bound.value))
        is QuadraticOptimizationResult.UnattainedLimit ->
            SourceAnswer.Limit(point(incumbent), value(incumbent.value), stated(bound))
        is QuadraticOptimizationResult.Unbounded ->
            SourceAnswer.Unbounded(point(incumbent), value(incumbent.value))
        is QuadraticOptimizationResult.BestFound ->
            SourceAnswer.Incumbent(point(incumbent), value(incumbent.value), bound?.let(::stated))
        is QuadraticOptimizationResult.Infeasible -> SourceAnswer.Infeasible
        is QuadraticOptimizationResult.Unknown -> SourceAnswer.Undecided(bound?.let(::stated))
    }
}
