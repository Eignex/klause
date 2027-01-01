package com.eignex.klause.theory

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.SourceBoolId
import com.eignex.klause.ir.SourceIntId
import com.eignex.klause.projection.PreparedFactorProjections
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.incumbent.Verification
import com.eignex.klause.solver.validation.LeafLinearEncoding
import com.eignex.klause.solver.validation.LeafLinearEncodingProvider
import com.eignex.klause.solver.validation.verifyRealCoordinates
import com.eignex.klause.util.ExecutionControl

internal fun PreparedFactorProjections.finiteLinearModel(
    sample: Sample,
    cancellation: ExecutionControl,
): Problem? = linearTheoryModel(EncodingTarget.LINEAR,
    problem.factors.indices.filter { problem.factors[it].variables.reals.isNotEmpty() },
    (0 until problem.numIntVars).associate { SourceIntId(it) to sample.exactIntValue(it) }, cancellation,
    (0 until problem.numBoolVars).associate { SourceBoolId(it) to sample.boolValue(it) })

internal fun PreparedFactorProjections.unconditionalFiniteLinearModel(
    cancellation: ExecutionControl,
): Problem? {
    val indices = problem.factors.indices.filter { problem.factors[it].variables.reals.isNotEmpty() }
    val request = requestEncoders(EncodingTarget.LINEAR, indices, emptyMap(), emptyMap(), cancellation) ?: return null
    if (request.encoders.any { it.support == EncoderSupport.CONDITIONED }) return null
    return linearTheoryModel(request)
}

internal class TheoryLeafLinearEncoding(private val encoded: Problem) : LeafLinearEncoding {
    override fun verify(point: Sample, cancellation: ExecutionControl): Boolean {
        if (encoded.encodingSourceRealCount != encoded.numRealVars) {
            return privateLinearCompletion(encoded, point, cancellation) == true
        }
        return !cancellation() && verifyRealCoordinates(encoded, point) is Verification.Accepted
    }
}

@InternalKlauseApi
fun PreparedFactorProjections.leafLinearEncoding(
    sample: Sample,
    cancellation: ExecutionControl = ExecutionControl.Never,
): LeafLinearEncoding? = finiteLinearModel(sample, cancellation)?.let(::TheoryLeafLinearEncoding)

@InternalKlauseApi
fun PreparedFactorProjections.leafLinearEncodingProvider(): LeafLinearEncodingProvider =
    TheoryLeafLinearEncodingProvider(this)

private class TheoryLeafLinearEncodingProvider(
    private val encoders: PreparedFactorProjections,
) : LeafLinearEncodingProvider {
    private var cached: LeafLinearEncoding? = null
    private var checkedUnconditional = false

    override fun resolve(sample: Sample, cancellation: ExecutionControl): LeafLinearEncoding? {
        if (!checkedUnconditional) {
            val unconditional = encoders.unconditionalFiniteLinearModel(cancellation)
            if (!cancellation()) {
                cached = unconditional?.let(::TheoryLeafLinearEncoding)
                checkedUnconditional = true
            }
        }
        return cached ?: encoders.finiteLinearModel(sample, cancellation)?.let(::TheoryLeafLinearEncoding)
    }
}
