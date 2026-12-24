package com.eignex.klause.util

// The first index in `[from, to)` where [before] fails, or [to] when it holds throughout. [before] must hold on a
// prefix of the range.
internal inline fun partitionPoint(from: Int, to: Int, before: (Int) -> Boolean): Int {
    var low = from
    var high = to
    while (low < high) {
        val middle = (low + high) ushr 1
        if (before(middle)) low = middle + 1 else high = middle
    }
    return low
}
