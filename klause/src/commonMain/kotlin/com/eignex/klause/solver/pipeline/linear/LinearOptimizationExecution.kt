package com.eignex.klause.solver.pipeline.linear

import com.eignex.klause.evidence.SourceClaim
import com.eignex.klause.evidence.SourceValue
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.result.LinearOptimizationResult
import com.eignex.klause.solver.open.OpenTheoryAssignment
import com.eignex.klause.solver.open.OpenTheoryOptimum
import com.eignex.util.numbers.BigFraction

internal fun LinearOptimizationResult.openOptimum(): OpenTheoryOptimum {
    val sign = if (scope.objective?.sense == ObjectiveSense.MAXIMIZE) BigFraction.MINUS_ONE else BigFraction.ONE
    val sampled = incumbent?.let { OpenTheoryAssignment.Sampled(it) }
    val score = value?.let { it * sign }
    if (gapClosed) return OpenTheoryOptimum.Optimal(requireNotNull(sampled), requireNotNull(score), stats, this,
        gapBound = ((requireNotNull(bound).claim as SourceClaim.Bound).value as SourceValue.Rational).value * sign)
    return when (val claim = terminal?.claim) {
        is SourceClaim.Optimal -> OpenTheoryOptimum.Optimal(OpenTheoryAssignment.Sampled(claim.sample),
            (claim.value as SourceValue.Rational).value * sign, stats, this)
        SourceClaim.Refutation -> OpenTheoryOptimum.Infeasible(stats, this)
        is SourceClaim.Ray -> OpenTheoryOptimum.Unbounded(OpenTheoryAssignment.Sampled(claim.sample),
            requireNotNull(score), stats, this)
        else -> OpenTheoryOptimum.Bounded(sampled, score, reason, stats, this)
    }
}
