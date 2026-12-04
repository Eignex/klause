package com.eignex.klause.solver.pipeline

import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.presolve.SourceMapping
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.validation.LinearSourceCheck
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction

internal fun FiniteExecutionRequest.incumbentCompletionCheck(
    reuse: FiniteIncumbentReuseControls,
): ((Sample, BigFraction, ExecutionControl) -> Boolean)? {
    val explicit = numericalCompanionParams?.sourceIncumbentCompletion == true
    if (!explicit && !reuse.automatic && !reuse.exactCapacityClosure && !reuse.defaultMixedResidual) {
        return null
    }
    val original = sourceInvocation?.linearSource ?: return null
    return original.incumbentCompletionCheck(sourceMapping)
}

internal fun PreparedLinearSource.incumbentCompletionCheck(
    mapping: SourceMapping?,
): (Sample, BigFraction, ExecutionControl) -> Boolean = { sample, value, token ->
    token.charge(sample.numBoolVars.toLong() + sample.numIntVars + sample.numRealVars +
        mapping?.stages.orEmpty().sumOf { it.rebuild.steps.size.toLong() })
    if (token()) false else {
        val lifted = mapping?.reconstructFrom(mapping.target, sample) ?: sample
        val witness = (check(lifted, token) as? LinearSourceCheck.Accepted)?.witness?.takeIf { it.exact }
        val sourceValue = witness?.objective?.let {
            val scaled = it * view.objectiveScale
            if (view.source.objective?.sense == ObjectiveSense.MAXIMIZE) scaled.negated() else scaled
        }
        val expected = mapping?.objectiveAdjustment?.sourceValue(value) ?: value
        !token() && sourceValue != null && sourceValue == expected
    }
}
