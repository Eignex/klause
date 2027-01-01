package com.eignex.klause.solver.pipeline

import com.eignex.klause.compile.CompiledSourceBinding
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.incumbent.Verification
import com.eignex.klause.solver.open.QuadraticOptimizationExecution
import com.eignex.klause.solver.result.QuadraticIncumbent
import com.eignex.klause.solver.result.QuadraticOptimizationResult
import com.eignex.klause.solver.result.withIncumbent
import com.eignex.klause.solver.source.PreparedSourceInvocation
import com.eignex.klause.solver.validation.finite.verifyOpenWitness
import com.eignex.klause.util.ExecutionControl

internal fun CompiledSourceBinding.bindOriginalSample(sample: Sample, cancellation: ExecutionControl): Sample? {
    val frame = sample.coordinateFrame
    require(frame == null || frame === originalProblem) { "source assignment retains a foreign coordinate frame" }
    if (cancellation()) return null
    if (verifyOpenWitness(originalProblem, sample, cancellation) !is Verification.Accepted) return null
    if (cancellation()) return null
    return sample.withCoordinateFrame(originalProblem)
}

internal fun CompiledSourceBinding.bindResult(
    invocation: PreparedSourceInvocation,
    native: QuadraticOptimizationExecution,
    stopped: () -> TerminationReason,
): QuadraticOptimizationExecution {
    require(invocation.source.originalSource === originalProblem)
    val stop = invocation.cancellation
    fun interrupted(): QuadraticOptimizationExecution = native.copy(result = QuadraticOptimizationResult.Unknown(
        null, stopped(), native.result.sense, native.result.stats,
    ))
    if (stop()) return interrupted()
    fun sample(point: Sample): Sample {
        stop.charge(point.numBoolVars.toLong() + point.numIntVars + point.numRealVars)
        require(point.coordinateFrame == null || point.coordinateFrame === originalProblem) {
            "checked source incumbent retains a foreign coordinate frame"
        }
        require(point.numBoolVars == originalProblem.numBoolVars && point.numIntVars == originalProblem.numIntVars &&
            point.numRealVars == originalProblem.numRealVars) { "checked source incumbent has incomplete coordinates" }
        return point.withCoordinateFrame(originalProblem)
    }
    fun incumbent(point: QuadraticIncumbent): QuadraticIncumbent = point.copy(sample = sample(point.sample))
    val result = (native.result as? QuadraticOptimizationResult.WithIncumbent)
        ?.let { it.withIncumbent(incumbent(it.incumbent)) } ?: native.result
    val publication = native.acceptedIncumbent?.let { it.copy(incumbent = incumbent(it.incumbent)) }
    if (stop()) return interrupted()
    return native.copy(result = result).also { it.retainPublication(publication) }
}
