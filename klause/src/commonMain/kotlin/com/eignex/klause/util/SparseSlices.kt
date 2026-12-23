package com.eignex.klause.util

import com.eignex.util.numbers.abs
import com.eignex.util.numbers.maxOf
import com.eignex.util.numbers.toLong
import kotlin.math.abs
import kotlin.math.sqrt

// Every entry point validates windows, indices and buffer aliasing before its first write, then runs an
// allocation-free loop over the caller's slices. A workspace is a dense accumulator, a mark array and a
// nonzero epoch: an entry whose mark differs from the epoch is stale and is overwritten rather than added to,
// and the touched list names what an epoch reached, so clearing costs what was written rather than the
// dimension. A cleared mark is zero, which is why an epoch never is. Scatter and gather indices must be unique
// within their slices; checking that without scratch would cost quadratic work or a full-dimension scan.
internal object SparseSlices {
    @Suppress("LongParameterList")
    fun scatterAxpy(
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
        validateScatter(
            indices, indexOffset, values, valueOffset, count,
            accumulator, marks, epoch, touched, touchedOffset, touchedCount,
        )

        return scatterAxpyUnchecked(
            alpha, indices, indexOffset, values, valueOffset, count,
            accumulator, marks, epoch, touched, touchedOffset, touchedCount,
        )
    }

    // Hot-path entry for callers whose slices and workspace buffers are already invariant-checked.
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
            if (marks[index] != epoch) {
                accumulator[index] = 0.0
                marks[index] = epoch
                touched[touchedOffset + total] = index
                total++
            }
            accumulator[index] += alpha * values[valueOffset + k]
        }
        return total
    }

    @Suppress("LongParameterList")
    fun gatherTouched(
        touched: IntArray,
        touchedOffset: Int,
        touchedCount: Int,
        accumulator: DoubleArray,
        outIndices: IntArray,
        outIndexOffset: Int,
        outValues: DoubleArray,
        outValueOffset: Int,
        compactExactZeros: Boolean = false,
    ): Int {
        validateGather(
            touched,
            touchedOffset,
            touchedCount,
            accumulator,
            outIndices,
            outIndexOffset,
            outValues,
            outValueOffset,
        )
        return gather(
            touched, touchedOffset, touchedCount, accumulator,
            outIndices, outIndexOffset, outValues, outValueOffset,
            compactExactZeros, marks = null,
        )
    }

    @Suppress("LongParameterList")
    fun gatherClearTouched(
        touched: IntArray,
        touchedOffset: Int,
        touchedCount: Int,
        accumulator: DoubleArray,
        marks: IntArray,
        outIndices: IntArray,
        outIndexOffset: Int,
        outValues: DoubleArray,
        outValueOffset: Int,
        compactExactZeros: Boolean = false,
    ): Int {
        requireShape(accumulator.size == marks.size) {
            "accumulator and marks lengths differ: ${accumulator.size} vs ${marks.size}"
        }
        validateGather(
            touched,
            touchedOffset,
            touchedCount,
            accumulator,
            outIndices,
            outIndexOffset,
            outValues,
            outValueOffset,
        )
        requireDistinct(marks, touched, "marks and touched")
        requireDistinct(marks, outIndices, "marks and output indices")
        return gather(
            touched, touchedOffset, touchedCount, accumulator,
            outIndices, outIndexOffset, outValues, outValueOffset,
            compactExactZeros, marks,
        )
    }

    fun clearTouched(touched: IntArray, touchedOffset: Int, touchedCount: Int, values: DoubleArray, marks: IntArray) {
        requireShape(values.size == marks.size) {
            "values and marks lengths differ: ${values.size} vs ${marks.size}"
        }
        requireWindow(touched.size, touchedOffset, touchedCount, "touched")
        requireDistinct(touched, marks, "touched and marks")
        validateIndices(touched, touchedOffset, touchedCount, values.size, "touched")

        clearTouchedUnchecked(touched, touchedOffset, touchedCount, values, marks)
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

    fun activeColumnMaxAbs(
        rowIndices: IntArray,
        indexOffset: Int,
        values: DoubleArray,
        valueOffset: Int,
        count: Int,
        activeRows: BooleanArray,
    ): Double {
        requireWindow(rowIndices.size, indexOffset, count, "row indices")
        requireWindow(values.size, valueOffset, count, "values")
        validateIndices(rowIndices, indexOffset, count, activeRows.size, "row indices")
        // A nonfinite entry answers NaN at once, since a magnitude comparison against it would be arbitrary, and
        // no active entry answers zero, so an empty column is distinguishable from one whose first entry won.
        var maximum = 0.0
        for (k in 0 until count) {
            if (!activeRows[rowIndices[indexOffset + k]]) continue
            val value = values[valueOffset + k]
            if (!value.isFinite()) return Double.NaN
            maximum = maxOf(maximum, abs(value))
        }
        return maximum
    }

    @Suppress("LongParameterList")
    fun pivotCandidatePositions(
        rowIndices: IntArray,
        indexOffset: Int,
        values: DoubleArray,
        valueOffset: Int,
        count: Int,
        activeRows: BooleanArray,
        columnMaximum: Double,
        absoluteTolerance: Double,
        relativeThreshold: Double,
        outPositions: IntArray,
        outOffset: Int,
    ): Int {
        require(columnMaximum.isFinite() && columnMaximum >= 0.0) {
            "column maximum must be finite and nonnegative, got $columnMaximum"
        }
        require(absoluteTolerance.isFinite() && absoluteTolerance >= 0.0) {
            "absolute tolerance must be finite and nonnegative, got $absoluteTolerance"
        }
        require(relativeThreshold.isFinite() && relativeThreshold >= 0.0) {
            "relative threshold must be finite and nonnegative, got $relativeThreshold"
        }
        requireWindow(rowIndices.size, indexOffset, count, "row indices")
        requireWindow(values.size, valueOffset, count, "values")
        requireWindow(outPositions.size, outOffset, count, "candidate output")
        requireNonoverlap(rowIndices, indexOffset, count, outPositions, outOffset, count, "row indices and candidates")
        validateIndices(rowIndices, indexOffset, count, activeRows.size, "row indices")

        // Two finite factors can still overflow, and a NaN cutoff would fail every comparison and report a
        // numerically broken column as merely unpivotable.
        val relativeCutoff = relativeThreshold * columnMaximum
        require(relativeCutoff.isFinite()) {
            "relative cutoff must be finite, got  * "
        }
        var written = 0
        for (k in 0 until count) {
            if (!activeRows[rowIndices[indexOffset + k]]) continue
            val value = values[valueOffset + k]
            if (!value.isFinite() || value == 0.0) continue
            val magnitude = abs(value)
            if (magnitude >= absoluteTolerance && magnitude >= relativeCutoff) {
                outPositions[outOffset + written] = k
                written++
            }
        }
        return written
    }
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

// Emission follows the touched order, the order entries were first reached; compaction is the one place an
// exact structural zero is dropped. Passing marks clears each entry as it is read, leaving the workspace reusable.
@Suppress("LongParameterList")
private fun gather(
    touched: IntArray,
    touchedOffset: Int,
    touchedCount: Int,
    accumulator: DoubleArray,
    outIndices: IntArray,
    outIndexOffset: Int,
    outValues: DoubleArray,
    outValueOffset: Int,
    compactExactZeros: Boolean,
    marks: IntArray?,
): Int {
    var written = 0
    for (k in 0 until touchedCount) {
        val index = touched[touchedOffset + k]
        val value = accumulator[index]
        if (!compactExactZeros || value != 0.0) {
            outIndices[outIndexOffset + written] = index
            outValues[outValueOffset + written] = value
            written++
        }
        if (marks != null) {
            accumulator[index] = 0.0
            marks[index] = 0
        }
    }
    return written
}

@Suppress("LongParameterList")
private fun validateScatter(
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
) {
    require(epoch != 0) { "scatter epoch must be nonzero" }
    requireShape(accumulator.size == marks.size) {
        "accumulator and marks lengths differ: ${accumulator.size} vs ${marks.size}"
    }
    requireWindow(indices.size, indexOffset, count, "indices")
    requireWindow(values.size, valueOffset, count, "values")
    requireWindow(touched.size, touchedOffset, touchedCount, "touched")
    requireDistinct(accumulator, values, "accumulator and values")
    requireDistinct(marks, indices, "marks and indices")
    requireDistinct(marks, touched, "marks and touched")
    validateIndices(indices, indexOffset, count, accumulator.size, "indices")

    var newTouches = 0
    for (k in 0 until count) {
        if (marks[indices[indexOffset + k]] != epoch) newTouches++
    }
    requireWindow(touched.size, touchedOffset + touchedCount, newTouches, "touched capacity")
    requireNonoverlap(
        indices,
        indexOffset,
        count,
        touched,
        touchedOffset,
        touchedCount + newTouches,
        "indices and touched",
    )
}

@Suppress("LongParameterList")
private fun validateGather(
    touched: IntArray,
    touchedOffset: Int,
    touchedCount: Int,
    accumulator: DoubleArray,
    outIndices: IntArray,
    outIndexOffset: Int,
    outValues: DoubleArray,
    outValueOffset: Int,
) {
    requireWindow(touched.size, touchedOffset, touchedCount, "touched")
    requireWindow(outIndices.size, outIndexOffset, touchedCount, "output indices")
    requireWindow(outValues.size, outValueOffset, touchedCount, "output values")
    requireDistinct(accumulator, outValues, "accumulator and output values")
    requireNonoverlap(
        touched,
        touchedOffset,
        touchedCount,
        outIndices,
        outIndexOffset,
        touchedCount,
        "touched and output indices",
    )
    validateIndices(touched, touchedOffset, touchedCount, accumulator.size, "touched")
}

private fun validateIndices(indices: IntArray, offset: Int, count: Int, dimension: Int, name: String) {
    for (k in 0 until count) {
        val index = indices[offset + k]
        requireIndex(index in 0 until dimension) { "$name entry $index is outside [0, $dimension)" }
    }
}

private fun requireWindow(length: Int, offset: Int, count: Int, name: String) {
    require(offset >= 0 && count >= 0 && offset.toLong() + count <= length) {
        "$name window [$offset, ${offset.toLong() + count}) exceeds length $length"
    }
}

private fun requireDistinct(first: Any, second: Any, name: String) {
    require(first !== second) { "$name must use distinct buffers" }
}

private fun requireNonoverlap(
    first: IntArray,
    firstOffset: Int,
    firstCount: Int,
    second: IntArray,
    secondOffset: Int,
    secondCount: Int,
    name: String,
) {
    require(first !== second || firstOffset + firstCount <= secondOffset || secondOffset + secondCount <= firstOffset) {
        "$name windows must not overlap"
    }
}

private inline fun requireShape(condition: Boolean, message: () -> String) {
    if (!condition) throw IllegalArgumentException(message())
}

private inline fun requireIndex(condition: Boolean, message: () -> String) {
    if (!condition) throw IndexOutOfBoundsException(message())
}
