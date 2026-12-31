package com.eignex.klause.util

import com.eignex.klause.InternalKlauseApi
import com.eignex.util.numbers.BigFraction
import kotlin.math.nextDown
import kotlin.math.nextUp

// Facts of binary64 arithmetic. Margins that depend on a solver's own tolerances live with that solver.

// Unit roundoff `2⁻⁵³`: the largest relative error of one correctly rounded operation.
@InternalKlauseApi
const val UNIT_ROUNDOFF: Double = 1.1102230246251565e-16

// Smallest positive normal value; below it a value loses leading digits.
@InternalKlauseApi
const val MIN_NORMAL: Double = 2.2250738585072014e-308

// `2⁵³`: every integer of at most this magnitude converts to a double exactly.
@InternalKlauseApi
const val MAX_EXACT_INTEGER: Long = 9_007_199_254_740_992L

@InternalKlauseApi
const val MAX_EXACT_INTEGER_DOUBLE: Double = MAX_EXACT_INTEGER.toDouble()

// `2⁵²`: every double of at least this magnitude is an integer.
@InternalKlauseApi
const val INTEGRAL_DOUBLE_LIMIT: Double = 4_503_599_627_370_496.0

// `2²⁷ + 1`: the Veltkamp split factor of Dekker's error-free product.
@InternalKlauseApi
const val VELTKAMP_SPLIT: Double = 134_217_729.0

// `2⁻⁹⁶⁸`: at this magnitude and above, every partial product of Dekker's error-free product is a multiple of the
// smallest subnormal, so none of them rounds.
@InternalKlauseApi
const val MIN_ERROR_FREE_PRODUCT: Double = 4.0083367200179456e-292

// `2⁶³`: smallest positive double that overflows signed 64-bit `Long`; every double with `|x| < TWO_POW_63`
// converts to `Long` without saturation or hitting `Long.MIN_VALUE`.
@InternalKlauseApi
const val TWO_POW_63: Double = 9_223_372_036_854_775_808.0

// Every integer of at most 15 decimal digits fits below `2⁵³` and converts to binary64 without rounding.
@InternalKlauseApi
const val MAX_EXACT_DECIMAL_DIGITS: Int = 15

// `10⁰..10²²`: every power of ten exact in binary64 (`5²² < 2⁵³ < 5²³`), enabling single-rounding decimal conversion.
@InternalKlauseApi
val EXACT_DECIMAL_POWERS_OF_TEN: DoubleArray = doubleArrayOf(
    1e0, 1e1, 1e2, 1e3, 1e4, 1e5, 1e6, 1e7, 1e8, 1e9, 1e10, 1e11,
    1e12, 1e13, 1e14, 1e15, 1e16, 1e17, 1e18, 1e19, 1e20, 1e21, 1e22,
)

// The stored fraction bits, and the offset of the exponent field above them.
@InternalKlauseApi
const val SIGNIFICAND_BITS: Int = 52

@InternalKlauseApi
const val EXPONENT_BIAS: Int = 1023

@InternalKlauseApi
const val SIGNIFICAND_MASK: Long = 0x000F_FFFF_FFFF_FFFFL

// `2^exponent` for an exponent of a normal value.
@InternalKlauseApi
fun powerOfTwo(exponent: Int): Double =
    Double.fromBits((exponent + EXPONENT_BIAS).toLong() shl SIGNIFICAND_BITS)

// Whether the magnitude is a normal power of two, so that multiplying by it only moves the exponent.
@InternalKlauseApi
fun Double.isPowerOfTwo(): Boolean =
    isFinite() && this != 0.0 && (toRawBits() and SIGNIFICAND_MASK) == 0L

// The binary64 value equal to this fraction, or null when rounding would change it.
@InternalKlauseApi
fun BigFraction.toDoubleExactOrNull(): Double? = toDouble().takeIf { BigFraction.ofDouble(it) == this }

@InternalKlauseApi
fun outwardAddLower(a: Double, b: Double): Double =
    outwardSum(a, b, Double.NEGATIVE_INFINITY) { it.nextDown() }

@InternalKlauseApi
fun outwardAddUpper(a: Double, b: Double): Double =
    outwardSum(a, b, Double.POSITIVE_INFINITY) { it.nextUp() }

// `outward` is the infinity the result rounds toward; it decides every indeterminate form.
private inline fun outwardSum(a: Double, b: Double, outward: Double, round: (Double) -> Double): Double = when {
    a == outward || b == outward -> outward
    a == -outward || b == -outward -> -outward
    a == 0.0 -> b
    b == 0.0 -> a
    a == -b -> 0.0
    else -> round(a + b)
}
