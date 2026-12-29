package com.eignex.klause.util

// Members in intrusive lists by count, so the ones with the fewest entries are found without a scan.
internal class CountBuckets(dimension: Int, maxCount: Int = dimension) {
    private val first = IntArray(maxCount + 1) { -1 }
    private val next = IntArray(dimension) { -1 }
    private val previous = IntArray(dimension) { -1 }
    private val count = IntArray(dimension) { -1 }

    fun first(size: Int): Int = first[size]

    fun next(index: Int): Int = next[index]

    fun isActive(index: Int): Boolean = count[index] >= 0

    fun reset() {
        first.fill(-1)
        next.fill(-1)
        previous.fill(-1)
        count.fill(-1)
    }

    fun move(index: Int, size: Int) {
        if (count[index] == size) return
        remove(index)
        count[index] = size
        val head = first[size]
        next[index] = head
        if (head >= 0) previous[head] = index
        first[size] = index
    }

    fun remove(index: Int) {
        val size = count[index]
        if (size < 0) return
        val before = previous[index]
        val after = next[index]
        if (before < 0) first[size] = after else next[before] = after
        if (after >= 0) previous[after] = before
        previous[index] = -1
        next[index] = -1
        count[index] = -1
    }
}
