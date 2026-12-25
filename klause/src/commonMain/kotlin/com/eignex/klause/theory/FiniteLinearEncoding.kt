package com.eignex.klause.theory

import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.SourceBoolId
import com.eignex.klause.ir.SourceIntId
import com.eignex.klause.projection.PreparedFactorProjections
import com.eignex.klause.solution.Sample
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
