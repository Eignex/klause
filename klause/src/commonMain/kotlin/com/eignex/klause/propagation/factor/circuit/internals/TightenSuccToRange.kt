package com.eignex.klause.propagation.factor.circuit.internals

import com.eignex.klause.propagation.PropagationState

internal fun tightenSuccToRange(state: PropagationState, succ: IntArray, n: Int): Boolean {
    for (i in succ.indices) {
        val v = succ[i]
        val d = state.intDomains[v]
        val newLo = maxOf(d.min, 0L)
        val newHi = minOf(d.max, (n - 1).toLong())
        if (newLo > newHi) return false
        if (newLo != d.min && !state.tightenIntMin(v, newLo)) return false
        if (newHi != d.max && !state.tightenIntMax(v, newHi)) return false
    }
    return true
}
