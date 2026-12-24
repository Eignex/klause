package com.eignex.klause.solver.pipeline.linear

import com.eignex.klause.bnb.linear.LinearAuthorityInvocation
import com.eignex.klause.evidence.SourceClaim
import com.eignex.klause.evidence.SourceProofContext
import com.eignex.klause.evidence.SourceValue
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.result.LinearOptimizationResult
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.open.OpenTheoryAssignment
import com.eignex.klause.solver.open.OpenTheoryOptimum
import com.eignex.klause.solver.open.TheoryParams
import com.eignex.util.numbers.BigFraction

/**
 * Optimize a complete exact affine source context through the shared Boolean and integer traversal.
 * Accepted callbacks carry owned witnesses and exact values in the context's original objective direction.
 * A limit's closure endpoint is never an incumbent. Callback failure closes the invocation and propagates.
 */
fun OpenTheoryPipeline.optimizeLinear(
    context: SourceProofContext,
    params: TheoryParams = TheoryParams(),
    onIncumbent: (Sample, BigFraction) -> Unit = { _, _ -> },
): LinearOptimizationResult {
    require(context.scope.objective != null) { "linear optimization requires a source objective" }
    return LinearAuthorityInvocation(context, params).use { invocation ->
        val result = invocation.run(onIncumbent)
        invocation.close()
        LinearOptimizationResult(context.scope, result.terminal, result.bound, result.incumbent,
            result.value, result.reason, invocation.stats, context.semantics, result.gapClosed)
    }
}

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
