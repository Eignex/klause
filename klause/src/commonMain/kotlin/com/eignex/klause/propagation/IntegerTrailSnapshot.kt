package com.eignex.klause.propagation

import com.eignex.klause.solver.Sample

internal fun PropagationState.snapshotIntegerTrail(
    slots: List<Int>,
    sample: Sample,
    choices: Map<Int, Pair<Int, Boolean>>,
): String = buildString {
    for (v in slots) {
        if (isNotEmpty()) append('|')
        append(v)
        if (v !in 0 until problem.numIntVars || v >= sample.numIntVars) {
            append(":unavailable")
            continue
        }
        val current = intDomains[v]
        val root = rootDomains[v]
        val moves = boundMoves[v]
        val count = moves?.size ?: 0
        val from = (count - 16).coerceAtLeast(0)
        append(":value=").append(sample.intValue(v)).append(":root=").append(root.min).append("..").append(root.max)
        append(":live=").append(current.min).append("..").append(current.max)
        append(":omitted=").append(from)
        if (moves == null) continue
        for (index in from until count) {
            val original = moves[index]
            val next = if (index + 1 == count) -1 else moves[index + 1]
            val before = checkNotNull(undo.domain[original])
            val after = if (next < 0) current else checkNotNull(undo.domain[next])
            if (before.min != after.min) {
                append(":ge=").append(after.min)
                appendTrailCause(
                    level = if (next < 0) intMinLevel[v] else undo.minLvl[next],
                    factor = if (next < 0) intMinReason[v] else undo.minReason[next],
                    hasAntecedents = (if (next < 0) intMinAntecedents[v] else undo.minAnt[next]) != null,
                    position = original, choices = choices, state = this@snapshotIntegerTrail,
                )
            }
            if (before.max != after.max) {
                append(":le=").append(after.max)
                appendTrailCause(
                    level = if (next < 0) intMaxLevel[v] else undo.maxLvl[next],
                    factor = if (next < 0) intMaxReason[v] else undo.maxReason[next],
                    hasAntecedents = (if (next < 0) intMaxAntecedents[v] else undo.maxAnt[next]) != null,
                    position = original, choices = choices, state = this@snapshotIntegerTrail,
                )
            }
        }
    }
}

private fun StringBuilder.appendTrailCause(
    level: Int,
    factor: Int,
    hasAntecedents: Boolean,
    position: Int,
    choices: Map<Int, Pair<Int, Boolean>>,
    state: PropagationState,
) {
    append('@').append(position).append(',').append(level)
    append(',').append(factor).append(',')
    val owner = state.problem.factors.getOrNull(factor)
    append(owner?.let { it::class.simpleName } ?: if (factor >= 0) "non-base" else "unowned")
    append(',').append(if (hasAntecedents) "antecedents" else "no-antecedents")
    if (level <= 0 || level > state.levelToDecisionVar.size) return
    val decision = state.levelToDecisionVar[level - 1]
    val bools = state.problem.numBoolVars
    append(',').append(if (decision < bools) "b" else "i")
    append(if (decision < bools) decision else decision - bools)
    choices[level]?.takeIf { it.first == decision }?.let {
        append(if (it.second) ",guided-variable" else ",selector-variable")
    }
}
