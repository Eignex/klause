package com.eignex.klause.util

// Orders [ids] bottom-up with [scratch] of the same size, and returns whichever of the two holds the result. The id of
// the earlier run goes first while [leftFirst] holds. [placed] follows every id written, so a caller can poll or yield.
internal inline fun stableMergeSort(
    ids: IntArray,
    scratch: IntArray,
    leftFirst: (left: Int, right: Int) -> Boolean,
    placed: () -> Unit,
): IntArray {
    var source = ids
    var target = scratch
    var width = 1
    while (width < source.size) {
        var from = 0
        while (from < source.size) {
            val mid = minOf(from.toLong() + width, source.size.toLong()).toInt()
            val end = minOf(mid.toLong() + width, source.size.toLong()).toInt()
            var left = from
            var right = mid
            for (out in from until end) {
                val takeLeft = right == end || (left < mid && leftFirst(source[left], source[right]))
                target[out] = if (takeLeft) source[left++] else source[right++]
                placed()
            }
            from = end
        }
        val sorted = target
        target = source
        source = sorted
        width = minOf(width.toLong() * 2, source.size.toLong()).toInt()
    }
    return source
}
