package com.eignex.klause.factor.bool.internals

import com.eignex.klause.ir.Lit
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.propagation.PropagationState

// -1 when every other literal is false.
internal fun findNonFalseLitExcept(state: PropagationState, literals: IntArray, excludeA: Int, excludeB: Int): Int {
    for (i in literals.indices) {
        if (i == excludeA || i == excludeB) continue
        if (!state.litFalse(literals[i])) return i
    }
    return -1
}

// Every other literal is an antecedent.
internal fun pinUnitLit(state: PropagationState, literals: IntArray, unitIdx: Int): Boolean {
    val unitLit = literals[unitIdx]
    val antecedents: IntArray? = if (literals.size <= 1) {
        null
    } else {
        val out = IntArray(literals.size - 1)
        var w = 0
        for (i in literals.indices) if (i != unitIdx) out[w++] = literals[i]
        out
    }
    return state.pinLit(unitLit, antecedents)
}

internal fun litTrueInLsState(state: LocalSearchState, literals: IntArray, idx: Int): Boolean {
    if (idx < 0) return false
    val lit = literals[idx]
    return Lit.evaluate(lit, state.assignment.boolValue(Lit.variable(lit)))
}

internal fun findTrueLitExcept(state: LocalSearchState, literals: IntArray, exclude1: Int, exclude2: Int = -1): Int {
    for (i in literals.indices) {
        if (i == exclude1 || i == exclude2) continue
        if (litTrueInLsState(state, literals, i)) return i
    }
    return -1
}
