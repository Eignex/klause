package com.eignex.klause.theory.qflra

import com.eignex.klause.ir.LinearRow
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Term

internal const val LIRA_UNASSIGNED = -1
internal const val LIRA_FALSE = 0
internal const val LIRA_TRUE = 1

internal fun IntArray.toCompleteValues(): BooleanArray = BooleanArray(size) { variable ->
    when (this[variable]) {
        LIRA_TRUE -> true
        LIRA_FALSE -> false
        else -> error("exact LIRA witness requested before Boolean assignment was complete")
    }
}

internal fun LinearRow.booleanVariables(): Set<Int> = buildSet {
    if (activator != LinearRow.ALWAYS) add(activator)
    for (k in 0 until this@booleanVariables.size) {
        if (Term.isBool(ref(k))) add(Lit.variable(Term.lit(ref(k))))
    }
}

internal fun LinearRow.truthUnder(bools: IntArray): Boolean? {
    for (k in 0 until size) {
        val reference = ref(k)
        if (Term.isBool(reference) && bools[Lit.variable(Term.lit(reference))] == LIRA_UNASSIGNED) return null
    }
    return activationUnder(bools)
}

internal fun PreparedSourceRow.truthUnder(bools: IntArray): Boolean? {
    if (booleans.any { bools[it] == LIRA_UNASSIGNED }) return null
    return row.activationUnder(bools)
}

private fun LinearRow.activationUnder(bools: IntArray): Boolean? {
    if (activator == LinearRow.ALWAYS) return true
    return when (bools[activator]) {
        LIRA_TRUE -> true
        LIRA_FALSE -> false
        else -> null
    }
}
