package com.eignex.klause.factor.table.internals

import com.eignex.util.arrays.argsortBy
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.LongArrayList
import com.eignex.util.collections.MutableIntObjectMap

// The positions each variable of a sequence occupies, ascending.
internal fun positionsByVariable(seq: IntArray): MutableIntObjectMap<IntArray> {
    val positions = MutableIntObjectMap<IntArrayList>()
    for (i in seq.indices) positions.getOrPut(seq[i]) { IntArrayList() }.add(i)
    val out = MutableIntObjectMap<IntArray>()
    positions.forEach { v, at -> out.put(v, at.toIntArray()) }
    return out
}

// Disjoint, non-adjacent inclusive intervals in ascending order.
internal class IntervalUnion(val lo: LongArrayList, val hi: LongArrayList) {
    fun covers(from: Long, to: Long): Boolean {
        var left = 0
        var right = lo.size - 1
        while (left <= right) {
            val mid = (left + right) ushr 1
            when {
                from < lo[mid] -> right = mid - 1
                from > hi[mid] -> left = mid + 1
                else -> return to <= hi[mid]
            }
        }
        return false
    }
}

internal inline fun mergeIntervals(rawLo: LongArrayList, rawHi: LongArrayList, visit: () -> Unit = {}): IntervalUnion {
    val count = rawLo.size
    val lo = LongArrayList(count)
    val hi = LongArrayList(count)
    val order = argsortBy(count) { a, b ->
        val cmp = rawLo[a].compareTo(rawLo[b])
        if (cmp != 0) cmp else rawHi[a].compareTo(rawHi[b])
    }
    for (k in 0 until count) {
        if (k > 0) visit()
        val nextLo = rawLo[order[k]]
        val nextHi = rawHi[order[k]]
        val last = hi.size - 1
        if (last < 0 || (hi[last] != Long.MAX_VALUE && nextLo > hi[last] + 1L)) {
            lo.add(nextLo)
            hi.add(nextHi)
        } else if (nextHi > hi[last]) {
            hi[last] = nextHi
        }
    }
    return IntervalUnion(lo, hi)
}
