package com.eignex.klause.factor.global.internals

import com.eignex.klause.InternalKlauseApi
import com.eignex.util.collections.MutableLongIntMap

@InternalKlauseApi
class GccCover(cover: LongArray, countLow: IntArray?, countHigh: IntArray?) {
    val indexByValue = MutableLongIntMap()
    val values: LongArray
    private val entryGroups: IntArray?

    init {
        for (value in cover) {
            if (!indexByValue.containsKey(value)) indexByValue.put(value, indexByValue.size)
        }
        if (indexByValue.size == cover.size) {
            values = cover
            entryGroups = null
        } else {
            val unique = LongArray(indexByValue.size)
            entryGroups = IntArray(cover.size) { entry ->
                val value = cover[entry]
                val group = indexByValue.getOrDefault(value, -1)
                unique[group] = value
                group
            }
            values = unique
        }
    }

    val hasRepeatedValues: Boolean get() = entryGroups != null
    val lowerBounds: IntArray? = intersect(countLow, Int.MIN_VALUE, ::maxOf)
    val upperBounds: IntArray? = intersect(countHigh, Int.MAX_VALUE, ::minOf)

    fun groupOf(entry: Int): Int = entryGroups?.get(entry) ?: entry

    private inline fun intersect(bounds: IntArray?, identity: Int, merge: (Int, Int) -> Int): IntArray? {
        if (bounds == null || entryGroups == null) return bounds
        val grouped = IntArray(values.size) { identity }
        for (entry in bounds.indices) {
            val group = entryGroups[entry]
            grouped[group] = merge(grouped[group], bounds[entry])
        }
        return grouped
    }
}
