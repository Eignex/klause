package com.eignex.klause.lowering

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.ir.IntDomain
import com.eignex.util.arrays.binarySearchInt

@InternalKlauseApi
class SetLayout(val universe: IntArray, val indicatorBoolIds: IntArray) {
    init {
        require(universe.size == indicatorBoolIds.size) { "SetLayout parallel arrays must have equal length" }
        for (i in 1 until universe.size) {
            require(universe[i - 1] < universe[i]) { "SetLayout universe must be strictly ascending" }
        }
    }
    val size: Int get() = universe.size
    fun indexOf(value: Int): Int = universe.binarySearchInt(value).let { if (it < 0) -1 else it }

    fun within(domain: IntDomain): SetLayout {
        val kept = universe.indices.filter { universe[it].toLong() in domain }
        return SetLayout(IntArray(kept.size) { universe[kept[it]] }, IntArray(kept.size) { indicatorBoolIds[kept[it]] })
    }
}
