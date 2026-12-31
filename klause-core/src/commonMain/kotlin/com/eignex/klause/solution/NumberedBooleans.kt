package com.eignex.klause.solution

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.ir.BooleanSourceLayout
import com.eignex.util.arrays.binarySearchInt
import com.eignex.util.collections.IntArrayList

// Only explicit dense export needs a buffer spanning all the declared ids.
@InternalKlauseApi
class NumberedBooleans(
    val layout: BooleanSourceLayout,
    val compact: Sample,
    extraTrue: IntArray,
    private val randomGap: ((Int) -> Boolean)?,
) {
    private val trueIds: IntArray

    init {
        val ids = IntArrayList()
        for (column in 0 until layout.active) if (compact.boolValue(column)) ids.add(layout.sourceId(column))
        for (id in extraTrue) ids.add(id)
        trueIds = ids.toIntArray().also { it.sort() }
    }

    fun value(id: Int): Boolean {
        require(id in 0 until layout.declared)
        if (trueIds.binarySearchInt(id) >= 0) return true
        return randomGap != null && layout.column(id) < 0 && randomGap(id)
    }

    fun copyInto(target: BooleanArray, end: Int) {
        require(end in 0..layout.declared)
        if (randomGap != null) {
            for (id in 0 until end) target[id] = value(id)
            return
        }
        target.fill(false, 0, end)
        for (id in trueIds) {
            if (id >= end) break
            target[id] = true
        }
    }

    fun distance(other: NumberedBooleans): Int {
        if (this === other) return 0
        if (randomGap != null || other.randomGap != null) {
            var distance = 0
            for (id in 0 until layout.declared) if (value(id) != other.value(id)) distance++
            return distance
        }
        var difference = trueIds.size + other.trueIds.size
        for (id in trueIds) if (other.value(id)) difference -= 2
        return difference
    }

    // Compose the BooleanArray hash step over an entire run of false values by squaring.
    fun contentHash(): Int {
        var hash = 1
        if (randomGap != null) {
            for (id in 0 until layout.declared) hash = hash * 31 + value(id).hashCode()
            return hash
        }
        var next = 0
        for (id in trueIds) {
            hash = skipFalse(hash, id - next) * 31 + true.hashCode()
            next = id + 1
        }
        return skipFalse(hash, layout.declared - next)
    }

    private fun skipFalse(initial: Int, count: Int): Int {
        var hash = initial
        var remaining = count
        var multiplier = 31
        var increment = false.hashCode()
        while (remaining > 0) {
            if ((remaining and 1) != 0) hash = hash * multiplier + increment
            increment += multiplier * increment
            multiplier *= multiplier
            remaining = remaining ushr 1
        }
        return hash
    }
}
