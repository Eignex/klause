package com.eignex.klause.theory.completion

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.Problem
import com.eignex.klause.projection.PreparedFactorProjections
import com.eignex.klause.solution.Sample
import com.eignex.klause.theory.BuiltInEncoderProvider
import com.eignex.klause.theory.EncodingTarget
import com.eignex.klause.theory.encoder
import com.eignex.klause.theory.finiteLinearModel
import com.eignex.klause.theory.linearTheoryModel
import com.eignex.klause.util.ExecutionControl

@InternalKlauseApi
fun PreparedFactorProjections.hasFixedLinearRows(cancellation: ExecutionControl): Boolean? {
    if (providers.encoder !== BuiltInEncoderProvider) return false
    for (factor in problem.factors) {
        if (cancellation()) return null
        if (factor.variables.reals.isNotEmpty() && (factor !is Linear || !factor.isUnconditional)) return false
    }
    return true
}

@InternalKlauseApi
class LinearCompletionEncoding(private val encoders: PreparedFactorProjections) {
    private var reusable: Boolean? = null
    private var encoded: Problem? = null
    val independentOfCandidate: Boolean get() = encoded != null

    fun modelFor(sample: Sample, cancellation: ExecutionControl): Problem? {
        if (cancellation()) return null
        encoded?.let { return it }
        if (reusable == null) {
            reusable = encoders.hasFixedLinearRows(cancellation) ?: return null
        }
        if (reusable != true) return encoders.finiteLinearModel(sample, cancellation)
        val indices = encoders.problem.factors.indices.filter {
            encoders.problem.factors[it].variables.reals.isNotEmpty()
        }
        // Empty conditions make this source model valid for every finite candidate in this worker.
        val prepared = encoders.linearTheoryModel(EncodingTarget.LINEAR, indices, cancellation = cancellation)
            ?: return null
        if (cancellation()) return null
        encoded = prepared
        return prepared
    }
}
