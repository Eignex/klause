package com.eignex.klause.util

import kotlin.math.abs
import kotlin.math.sqrt

// Allocation-free loops over the caller's slices. Nothing here checks windows, indices or buffer aliasing: callers
// hold those invariants. A workspace is a dense accumulator, a mark array and a nonzero epoch: an entry whose mark
// differs from the epoch is stale and is overwritten rather than added to, and the touched list names what an epoch
// reached, so clearing costs what was written rather than the dimension. A cleared mark is zero, which is why an
// epoch never is.
internal object SparseSlices {
    @Suppress("LongParameterList")
    fun scatterAxpyUnchecked(
        alpha: Double,
        indices: IntArray,
        indexOffset: Int,
        values: DoubleArray,
        valueOffset: Int,
        count: Int,
        accumulator: DoubleArray,
        marks: IntArray,
        epoch: Int,
        touched: IntArray,
        touchedOffset: Int,
        touchedCount: Int,
    ): Int {
        var total = touchedCount
        for (k in 0 until count) {
            val index = indices[indexOffset + k]
            val previous = if (marks[index] == epoch) {
                accumulator[index]
            } else {
                marks[index] = epoch
                touched[touchedOffset + total] = index
                total++
                0.0
            }
            accumulator[index] = previous + alpha * values[valueOffset + k]
        }
        return total
    }

    @Suppress("LongParameterList")
    fun scatterAxpyDenseUnchecked(
        alpha: Double,
        indices: IntArray,
        indexOffset: Int,
        values: DoubleArray,
        valueOffset: Int,
        count: Int,
        accumulator: DoubleArray,
    ) {
        for (k in 0 until count) {
            accumulator[indices[indexOffset + k]] += alpha * values[valueOffset + k]
        }
    }

    fun clearTouchedUnchecked(
        touched: IntArray,
        touchedOffset: Int,
        touchedCount: Int,
        values: DoubleArray,
        marks: IntArray,
    ) {
        for (k in 0 until touchedCount) {
            val index = touched[touchedOffset + k]
            values[index] = 0.0
            marks[index] = 0
        }
    }

    fun nrm2(values: DoubleArray): Double = euclideanNorm(values.size) { values[it] }
}

// The norm of the [count] values [valueAt] reads, rescaled when the plain sum of squares leaves the normal range.
internal inline fun euclideanNorm(count: Int, valueAt: (Int) -> Double): Double {
    var squares = 0.0
    var k = 0
    if (count >= 64) {
        // Independent sums avoid serialising every load behind one addition chain.
        var squares1 = 0.0
        var squares2 = 0.0
        var squares3 = 0.0
        while (k < count - 3) {
            val v0 = valueAt(k)
            val v1 = valueAt(k + 1)
            val v2 = valueAt(k + 2)
            val v3 = valueAt(k + 3)
            squares += v0 * v0
            squares1 += v1 * v1
            squares2 += v2 * v2
            squares3 += v3 * v3
            k += 4
        }
        squares += squares1 + squares2 + squares3
    }
    while (k < count) {
        val v = valueAt(k)
        squares += v * v
        k++
    }
    if (squares.isFinite() && squares >= MIN_NORMAL) return sqrt(squares)
    var maximum = 0.0
    for (i in 0 until count) {
        val magnitude = abs(valueAt(i))
        if (magnitude > maximum) maximum = magnitude
    }
    if (maximum == 0.0 || maximum.isInfinite()) return sqrt(squares)
    var scaledSquares = 0.0
    for (i in 0 until count) {
        val scaled = valueAt(i) / maximum
        scaledSquares += scaled * scaled
    }
    return maximum * sqrt(scaledSquares)
}
