package com.eignex.klause.localsearch.factor.scheduling

import com.eignex.klause.util.partitionPoint
import com.eignex.klause.util.stableMergeSort
import com.eignex.util.arrays.argsortBy

// Sweep-line pair count over positive-size rectangles; exact in Long, including ends overflowing Long.MAX_VALUE.
internal fun countPositiveRectOverlaps(
    xs: LongArray,
    ys: LongArray,
    widths: LongArray,
    heights: LongArray,
    count: Int,
    checkWork: (() -> Unit)?,
): Long {
    if (count < 2) return 0L
    val uniqueY = compressYCoordinates(ys, heights, count, checkWork)
    val infRank = uniqueY.size + 1
    val yStartRank = IntArray(count) { k ->
        checkWork?.invoke()
        rankOf(uniqueY, ys[k]) + 1
    }
    val yEndRank = IntArray(count) { k ->
        checkWork?.invoke()
        val y = ys[k]
        val h = heights[k]
        if (y <= Long.MAX_VALUE - h) rankOf(uniqueY, y + h) + 1 else infRank
    }
    val eventX = LongArray(count * 2)
    val eventCode = IntArray(count * 2)
    var eventCount = 0
    for (k in 0 until count) {
        checkWork?.invoke()
        val x = xs[k]
        val w = widths[k]
        eventX[eventCount] = x
        eventCode[eventCount] = k
        eventCount++
        if (x <= Long.MAX_VALUE - w) {
            eventX[eventCount] = x + w
            eventCode[eventCount] = k.inv()
            eventCount++
        }
    }
    val order = overlapOrder(eventCount, checkWork) { a, b ->
        val cmp = eventX[a].compareTo(eventX[b])
        if (cmp != 0) cmp else (eventCode[a] >= 0).compareTo(eventCode[b] >= 0)
    }
    return sweepYIntervals(order, eventCode, yStartRank, yEndRank, infRank, checkWork)
}

private fun compressYCoordinates(
    ys: LongArray,
    heights: LongArray,
    count: Int,
    checkWork: (() -> Unit)?,
): LongArray {
    val raw = LongArray(count * 2)
    var n = 0
    for (k in 0 until count) {
        checkWork?.invoke()
        val y = ys[k]
        val h = heights[k]
        raw[n++] = y
        if (y <= Long.MAX_VALUE - h) raw[n++] = y + h
    }
    val order = if (checkWork == null) {
        raw.sort(0, n)
        null
    } else {
        overlapOrder(n, checkWork) { a, b -> raw[a].compareTo(raw[b]) }
    }
    val sorted = if (order == null) raw else LongArray(n)
    var unique = 0
    for (i in 0 until n) {
        checkWork?.invoke()
        val y = raw[if (order == null) i else order[i]]
        if (unique == 0 || y != sorted[unique - 1]) sorted[unique++] = y
    }
    return sorted.copyOf(unique)
}

// Poll on every placement, including the tail of a run that needs no more comparisons.
private inline fun overlapOrder(size: Int, noinline checkWork: (() -> Unit)?, compare: (Int, Int) -> Int): IntArray {
    if (checkWork == null) return argsortBy(size, compare)
    val ids = IntArray(size) {
        checkWork()
        it
    }
    return stableMergeSort(ids, IntArray(size), { a, b -> compare(a, b) <= 0 }, checkWork)
}

private fun sweepYIntervals(
    order: IntArray,
    eventCode: IntArray,
    yStartRank: IntArray,
    yEndRank: IntArray,
    infRank: Int,
    checkWork: (() -> Unit)?,
): Long {
    val yStartBit = IntArray(infRank + 1)
    val yEndBit = IntArray(infRank + 1)
    var overlaps = 0L
    for (idx in order.indices) {
        checkWork?.invoke()
        val code = eventCode[order[idx]]
        if (code < 0) {
            val k = code.inv()
            bitAdd(yStartBit, yStartRank[k], -1)
            bitAdd(yEndBit, yEndRank[k], -1)
        } else {
            val yStart = yStartRank[code]
            val yEnd = yEndRank[code]
            overlaps += (bitSum(yStartBit, yEnd - 1) - bitSum(yEndBit, yStart)).toLong()
            bitAdd(yStartBit, yStart, 1)
            bitAdd(yEndBit, yEnd, 1)
        }
    }
    return overlaps
}

private fun rankOf(uniqueY: LongArray, y: Long): Int = partitionPoint(0, uniqueY.size) { uniqueY[it] < y }

private fun bitAdd(bit: IntArray, index: Int, delta: Int) {
    var i = index
    while (i < bit.size) {
        bit[i] += delta
        i += i and -i
    }
}

private fun bitSum(bit: IntArray, index: Int): Int {
    var i = index
    var sum = 0
    while (i > 0) {
        sum += bit[i]
        i -= i and -i
    }
    return sum
}
