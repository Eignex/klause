package com.eignex.klause.solver.pipeline.linear

import com.eignex.klause.bnb.linear.LinearAuthorityInvocation
import com.eignex.klause.evidence.SourceProofContext
import com.eignex.klause.result.LinearOptimizationResult
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.open.TheoryParams
import com.eignex.util.numbers.BigFraction

// Optimizes one complete affine context. Callbacks carry values in the context's original objective direction.
internal fun OpenTheoryPipeline.optimizeLinear(
    context: SourceProofContext,
    params: TheoryParams = TheoryParams(),
    onIncumbent: (Sample, BigFraction) -> Unit = { _, _ -> },
): LinearOptimizationResult = LinearAuthorityInvocation(context, params).use { invocation ->
    val result = invocation.run(onIncumbent)
    invocation.close()
    LinearOptimizationResult(context.scope, result.terminal, result.bound, result.incumbent,
        result.value, result.reason, invocation.stats, context.semantics, result.gapClosed)
}
