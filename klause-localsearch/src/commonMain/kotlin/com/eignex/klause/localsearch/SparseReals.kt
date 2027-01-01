package com.eignex.klause.localsearch

import com.eignex.util.collections.IntArrayList
import kotlin.math.abs

// A vector over the real columns that lists the columns it holds, so clearing and scanning cost what it holds.
internal class SparseReals(count: Int) {
    private val values = DoubleArray(count)
    private val present = BooleanArray(count)
    private val held = IntArrayList()

    val size: Int get() = held.size
    val largest: Double
        get() {
            var magnitude = 0.0
            for (i in 0 until size) magnitude = maxOf(magnitude, abs(values[held[i]]))
            return magnitude
        }

    fun columnAt(index: Int): Int = held[index]
    operator fun contains(real: Int): Boolean = present[real]
    operator fun get(real: Int): Double = values[real]

    operator fun set(real: Int, value: Double) {
        if (!present[real]) {
            present[real] = true
            held.add(real)
        }
        values[real] = value
    }

    fun add(real: Int, change: Double) {
        set(real, values[real] + change)
    }

    fun addScaled(other: PackedReals, scale: Double) {
        for (i in other.reals.indices) add(other.reals[i], scale * other.values[i])
    }

    fun addScaled(other: SparseReals, scale: Double) {
        for (i in 0 until other.size) other.held[i].let { add(it, scale * other.values[it]) }
    }

    fun clear() {
        for (i in 0 until size) {
            values[held[i]] = 0.0
            present[held[i]] = false
        }
        held.clear()
    }

    fun pack(): PackedReals = held.toIntArray().let { reals ->
        PackedReals(reals, DoubleArray(reals.size) { values[reals[it]] })
    }
}

internal class PackedReals(val reals: IntArray, val values: DoubleArray)
