package com.eignex.klause.lowering

import com.eignex.util.arrays.binarySearchInt

internal class SetLayout(val universe: IntArray, val indicatorBoolIds: IntArray) {
    init {
        require(universe.size == indicatorBoolIds.size) { "SetLayout parallel arrays must have equal length" }
        for (i in 1 until universe.size) {
            require(universe[i - 1] < universe[i]) { "SetLayout universe must be strictly ascending" }
        }
    }
    val size: Int get() = universe.size
    fun indexOf(value: Int): Int = universe.binarySearchInt(value).let { if (it < 0) -1 else it }
}
