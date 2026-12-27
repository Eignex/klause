package com.eignex.klause.factor.scheduling

import com.eignex.util.arrays.argsortBy

// Sweep-line pair count over positive-size rectangles; exact in Long, including ends overflowing Long.MAX_VALUE.
internal fun countPositiveRectOverlaps(
    xs: LongArray,
    ys: LongArray,
    widths: LongArray,
    heights: LongArray,
    count: Int,
): Long {
    if (count < 2) return 0L
    val uniqueY = compressYCoordinates(ys, heights, count)
    val uniqueYCount = uniqueY.size
    val infRank = uniqueYCount + 1
    val yStartRank = IntArray(count) { k -> lowerBound(uniqueY, uniqueYCount, ys[k]) + 1 }
    val yEndRank = IntArray(count) { k ->
        val y = ys[k]
        val h = heights[k]
        if (y <= Long.MAX_VALUE - h) lowerBound(uniqueY, uniqueYCount, y + h) + 1 else infRank
    }
    val eventX = LongArray(count * 2)
    val eventCode = IntArray(count * 2)
    var eventCount = 0
    for (k in 0 until count) {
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
    val order = argsortBy(eventCount) { a, b ->
        val cmp = eventX[a].compareTo(eventX[b])
        if (cmp != 0) cmp else (eventCode[a] >= 0).compareTo(eventCode[b] >= 0)
    }
    return sweepYIntervals(order, eventCode, yStartRank, yEndRank, infRank)
}

private fun compressYCoordinates(ys: LongArray, heights: LongArray, count: Int): LongArray {
    val raw = LongArray(count * 2)
    var n = 0
    for (k in 0 until count) {
        val y = ys[k]
        val h = heights[k]
        raw[n++] = y
        if (y <= Long.MAX_VALUE - h) raw[n++] = y + h
    }
    raw.sort(0, n)
    var unique = 0
    for (i in 0 until n) {
        if (unique == 0 || raw[i] != raw[unique - 1]) raw[unique++] = raw[i]
    }
    return raw.copyOf(unique)
}

private fun sweepYIntervals(
    order: IntArray,
    eventCode: IntArray,
    yStartRank: IntArray,
    yEndRank: IntArray,
    infRank: Int,
): Long {
    val yStartBit = IntArray(infRank + 1)
    val yEndBit = IntArray(infRank + 1)
    var overlaps = 0L
    for (idx in order.indices) {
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

private fun lowerBound(sorted: LongArray, size: Int, target: Long): Int {
    var lo = 0
    var hi = size
    while (lo < hi) {
        val mid = (lo + hi) ushr 1
        if (sorted[mid] < target) lo = mid + 1 else hi = mid
    }
    return lo
}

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
