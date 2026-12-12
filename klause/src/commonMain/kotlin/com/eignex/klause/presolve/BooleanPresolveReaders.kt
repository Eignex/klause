package com.eignex.klause.presolve

import com.eignex.klause.ir.Factor
import com.eignex.util.collections.IntArrayList

// Each list keeps stable factor slots in order. A dropped slot remains in its lists until reseeding.
internal class BooleanPresolveReaders(
    private val slots: List<Factor?>,
    boolCount: Int,
) {
    private val readers = arrayOfNulls<IntArrayList>(boolCount)
    val slotCount: Int get() = slots.size

    fun factor(id: Int): Factor? = slots[id]

    fun rows(variable: Int): IntArrayList? = readers[variable]

    fun record(variable: Int, id: Int) {
        (readers[variable] ?: IntArrayList(0).also { readers[variable] = it }).add(id)
    }

    fun added(id: Int, factor: Factor, visit: (() -> Unit)?) {
        for (v in factor.boolVars) {
            visit?.invoke()
            record(v, id)
        }
    }
}
