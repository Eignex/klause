package com.eignex.klause.util

import kotlin.math.abs

// The equilibration passes the LP engine runs by default.
internal const val DEFAULT_EQUILIBRATION_PASSES = 4

// Every nonzero magnitude inside [0.2, 5] leaves a matrix unscaled.
internal const val NO_SCALING_MIN_MAGNITUDE: Double = 0.2
internal const val NO_SCALING_MAX_MAGNITUDE: Double = 5.0

internal const val MIN_SCALE_EXPONENT = -1022
internal const val MAX_SCALE_EXPONENT = 1022

// Geometric power-of-two equilibration of the column-major matrix `(colPtr, rowIdx, values)` with `n` columns and
// `m` rows: each pass rounds the largest scaled magnitude of every row, then of every column, to one. The exponents
// accumulate in `rowExponents` and `columnExponents`, so the scaled entry is `2^(p(i) + q(j)) a(i, j)`. Zero
// magnitudes never move an exponent, and a line holding a non-finite one keeps its exponent. Each column visit charges
// its entries to `control` and polls it; false when `control` stopped the passes, leaving the exponents partial.
internal fun equilibrateByPowersOfTwo(
    n: Int,
    m: Int,
    colPtr: IntArray,
    rowIdx: IntArray,
    values: DoubleArray,
    rowExponents: IntArray,
    columnExponents: IntArray,
    passes: Int,
    control: ExecutionControl = ExecutionControl.Never,
): Boolean {
    val rowMaximum = IntArray(m)
    repeat(passes) {
        rowMaximum.fill(NO_MAGNITUDE)
        for (j in 0 until n) {
            if (stopped(control, colPtr[j + 1] - colPtr[j])) return false
            for (k in colPtr[j] until colPtr[j + 1]) {
                val row = rowIdx[k]
                if (rowMaximum[row] == NON_FINITE) continue
                val log = roundedBinaryLog(abs(values[k]))
                rowMaximum[row] = when (log) {
                    NO_MAGNITUDE -> rowMaximum[row]
                    NON_FINITE -> NON_FINITE
                    else -> maxOf(rowMaximum[row], log + rowExponents[row] + columnExponents[j])
                }
            }
        }
        for (i in 0 until m) {
            val maximum = rowMaximum[i]
            if (maximum != NO_MAGNITUDE && maximum != NON_FINITE) {
                rowExponents[i] = (rowExponents[i] - maximum).coerceIn(MIN_SCALE_EXPONENT, MAX_SCALE_EXPONENT)
            }
        }
        for (j in 0 until n) {
            if (stopped(control, colPtr[j + 1] - colPtr[j])) return false
            var maximum = NO_MAGNITUDE
            for (k in colPtr[j] until colPtr[j + 1]) {
                val log = roundedBinaryLog(abs(values[k]))
                if (log == NON_FINITE) {
                    maximum = NON_FINITE
                    break
                }
                if (log != NO_MAGNITUDE) maximum = maxOf(maximum, log + rowExponents[rowIdx[k]] + columnExponents[j])
            }
            if (maximum != NO_MAGNITUDE && maximum != NON_FINITE) {
                columnExponents[j] = (columnExponents[j] - maximum).coerceIn(MIN_SCALE_EXPONENT, MAX_SCALE_EXPONENT)
            }
        }
    }
    return true
}

private fun stopped(control: ExecutionControl, entries: Int): Boolean {
    control.charge(entries + 1L)
    return control()
}

// Whether every nonzero magnitude lies inside the window where equilibration declines to scale.
internal fun withinNoScalingWindow(minimumMagnitude: Double, maximumMagnitude: Double, entries: Int): Boolean =
    entries == 0 || (minimumMagnitude >= NO_SCALING_MIN_MAGNITUDE && maximumMagnitude <= NO_SCALING_MAX_MAGNITUDE)

// `round(log2(magnitude))` with ties up, from the bits alone so every platform's math library agrees: the binary
// exponent, plus one once the significand reaches `sqrt(2)`, where its own logarithm reaches one half. A zero
// magnitude reads `NO_MAGNITUDE` and a non-finite one `NON_FINITE`.
internal fun roundedBinaryLog(magnitude: Double): Int {
    if (magnitude == 0.0) return NO_MAGNITUDE
    if (!magnitude.isFinite()) return NON_FINITE
    var bits = magnitude.toRawBits()
    var exponent = (bits ushr SIGNIFICAND_BITS).toInt() - EXPONENT_BIAS
    if (exponent == -EXPONENT_BIAS) {
        bits = (magnitude * SUBNORMAL_LIFT).toRawBits()
        exponent = (bits ushr SIGNIFICAND_BITS).toInt() - EXPONENT_BIAS - SUBNORMAL_LIFT_EXPONENT
    }
    return exponent + if (bits and SIGNIFICAND_MASK >= SQRT_TWO_SIGNIFICAND) 1 else 0
}

private const val NO_MAGNITUDE = Int.MIN_VALUE
private const val NON_FINITE = Int.MAX_VALUE
private const val SIGNIFICAND_BITS = 52
private const val EXPONENT_BIAS = 1023
private const val SIGNIFICAND_MASK = 0x000F_FFFF_FFFF_FFFFL
private const val SUBNORMAL_LIFT_EXPONENT = 54
private const val SUBNORMAL_LIFT = 18014398509481984.0

// The significand bits of the least double at or above `sqrt(2)`, whose neighbour below lies under it.
private val SQRT_TWO_SIGNIFICAND = 1.4142135623730951.toRawBits() and SIGNIFICAND_MASK
