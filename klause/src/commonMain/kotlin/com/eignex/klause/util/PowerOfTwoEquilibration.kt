package com.eignex.klause.util

import kotlin.math.abs
import kotlin.math.ln
import kotlin.math.roundToInt

// The equilibration passes the LP engine runs by default.
internal const val DEFAULT_EQUILIBRATION_PASSES = 4

// Every nonzero magnitude inside [0.2, 5] leaves a matrix unscaled.
internal const val NO_SCALING_MIN_MAGNITUDE: Double = 0.2
internal const val NO_SCALING_MAX_MAGNITUDE: Double = 5.0

internal const val MIN_SCALE_EXPONENT = -1022
internal const val MAX_SCALE_EXPONENT = 1022

// Geometric power-of-two equilibration of the column-major matrix `(colPtr, rowIdx, values)` with [n] columns and
// [m] rows: each pass rounds the largest scaled magnitude of every row, then of every column, to one. The exponents
// accumulate in [rowExponents] and [columnExponents], so the scaled entry is `2^(p(i) + q(j)) a(i, j)`. Zero and
// non-finite magnitudes never move an exponent.
internal fun equilibrateByPowersOfTwo(
    n: Int,
    m: Int,
    colPtr: IntArray,
    rowIdx: IntArray,
    values: DoubleArray,
    rowExponents: IntArray,
    columnExponents: IntArray,
    passes: Int,
) {
    val rowMaximum = DoubleArray(m)
    repeat(passes) {
        rowMaximum.fill(Double.NEGATIVE_INFINITY)
        for (j in 0 until n) {
            for (k in colPtr[j] until colPtr[j + 1]) {
                val row = rowIdx[k]
                rowMaximum[row] = maxOf(
                    rowMaximum[row],
                    binaryLog(abs(values[k])) + rowExponents[row] + columnExponents[j],
                )
            }
        }
        for (i in 0 until m) {
            if (rowMaximum[i].isFinite()) {
                rowExponents[i] =
                    (rowExponents[i] - rowMaximum[i].roundToInt()).coerceIn(MIN_SCALE_EXPONENT, MAX_SCALE_EXPONENT)
            }
        }
        for (j in 0 until n) {
            var maximum = Double.NEGATIVE_INFINITY
            for (k in colPtr[j] until colPtr[j + 1]) {
                val row = rowIdx[k]
                maximum = maxOf(maximum, binaryLog(abs(values[k])) + rowExponents[row] + columnExponents[j])
            }
            if (maximum.isFinite()) {
                columnExponents[j] =
                    (columnExponents[j] - maximum.roundToInt()).coerceIn(MIN_SCALE_EXPONENT, MAX_SCALE_EXPONENT)
            }
        }
    }
}

// Whether every nonzero magnitude lies inside the window where equilibration declines to scale.
internal fun withinNoScalingWindow(minimumMagnitude: Double, maximumMagnitude: Double, entries: Int): Boolean =
    entries == 0 || (minimumMagnitude >= NO_SCALING_MIN_MAGNITUDE && maximumMagnitude <= NO_SCALING_MAX_MAGNITUDE)

private fun binaryLog(value: Double): Double = ln(value) / LN_TWO

private const val LN_TWO = 0.6931471805599453
