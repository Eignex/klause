package com.eignex.klause.presolve

import com.eignex.klause.ir.Factor

/**
 * Integer-variable occurrence index over a pass's live factor list in CSR layout: the factors mentioning
 * `v` are the dense indices `offsets(v) until offsets(v + 1)` of `flat`, ascending.
 */
class SharedIntOccurrence internal constructor(internal val offsets: IntArray, internal val flat: IntArray) {
    internal fun count(v: Int): Int = offsets[v + 1] - offsets[v]

    internal inline fun forEach(v: Int, action: (Int) -> Unit) {
        for (i in offsets[v] until offsets[v + 1]) action(flat[i])
    }

    internal companion object {
        fun build(factors: Array<Factor>, numIntVars: Int): SharedIntOccurrence {
            val offsets = IntArray(numIntVars + 1)
            for (factor in factors) for (v in factor.intVars) offsets[v + 1]++
            for (v in 0 until numIntVars) offsets[v + 1] += offsets[v]
            val cursor = offsets.copyOf()
            val flat = IntArray(offsets[numIntVars])
            for (id in factors.indices) for (v in factors[id].intVars) flat[cursor[v]++] = id
            return SharedIntOccurrence(offsets, flat)
        }
    }
}
