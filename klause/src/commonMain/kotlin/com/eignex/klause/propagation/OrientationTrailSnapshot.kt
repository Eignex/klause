package com.eignex.klause.propagation

import com.eignex.klause.solver.Sample

internal fun PropagationState.snapshotOrientationTrail(
    bools: IntArray,
    ints: IntArray,
    sample: Sample,
    observed: MutableSet<List<Boolean>>,
): String? {
    if (levelToDecisionVar.size == 0 ||
        bools.any { it !in 0 until minOf(problem.numBoolVars, sample.numBoolVars) } ||
        ints.any { it !in 0 until minOf(problem.numIntVars, sample.numIntVars) }
    ) return null
    val pattern = bools.map(sample::boolValue)
    if (pattern.indices.any { boolValues[bools[it]] != pattern[it] }) return null
    for (slot in ints) {
        val domain = intDomains[slot]
        if (domain.min != domain.max || domain.min != sample.intValue(slot)) return null
    }
    if (!observed.add(pattern)) return null
    return buildString {
        append("depth=").append(levelToDecisionVar.size)
        for (slot in ints) append("|i").append(slot).append('=').append(sample.intValue(slot))
        for (slot in bools) {
            val level = boolLevel[slot]
            val factor = boolReason[slot]
            val owner = problem.factors.getOrNull(factor)
            append("|b").append(slot).append('=').append(sample.boolValue(slot))
            append('@').append(boolPinPos[slot]).append(',').append(level).append(',').append(factor).append(',')
            append(owner?.let { it::class.simpleName } ?: if (factor >= 0) "non-base" else "unowned")
            append(',').append(if (boolAntecedents[slot] == null) "no-antecedents" else "antecedents")
            if (level in 1..levelToDecisionVar.size) {
                val decision = levelToDecisionVar[level - 1]
                val boolCount = problem.numBoolVars
                append(',').append(if (decision < boolCount) "b$decision" else "i${decision - boolCount}")
            }
        }
    }
}
