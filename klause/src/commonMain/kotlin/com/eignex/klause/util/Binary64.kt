package com.eignex.klause.util

// Facts of binary64 arithmetic. Margins that depend on a solver's own tolerances live with that solver.

// Unit roundoff `2⁻⁵³`: the largest relative error of one correctly rounded operation.
internal const val UNIT_ROUNDOFF: Double = 1.1102230246251565e-16

// Smallest positive normal value; below it a value loses leading digits.
internal const val MIN_NORMAL: Double = 2.2250738585072014e-308

// `2⁵³`: every integer of at most this magnitude converts to a double exactly.
internal const val MAX_EXACT_INTEGER: Long = 9_007_199_254_740_992L
internal const val MAX_EXACT_INTEGER_DOUBLE: Double = MAX_EXACT_INTEGER.toDouble()

// `2⁵²`: every double of at least this magnitude is an integer.
internal const val INTEGRAL_DOUBLE_LIMIT: Double = 4_503_599_627_370_496.0

// `2²⁷ + 1`: the Veltkamp split factor of Dekker's error-free product.
internal const val VELTKAMP_SPLIT: Double = 134_217_729.0

// `2⁻⁴⁵⁰` and `2⁴⁵⁰`: normal-range bounds for Dekker's 27-bit exact-product verification so low-half
// products stay well above `sqrt(MIN_NORMAL)` (no subnormal underflow) and `VELTKAMP_SPLIT * x` stays
// well below `MAX_VALUE` (no overflow).
internal const val DEKKER_MIN_NORMAL: Double = 3.4375748966041736e-136
internal const val DEKKER_MAX_NORMAL: Double = 2.9090275120554368e+135

// `2⁶³`: smallest positive double that overflows signed 64-bit `Long`; every double with `|x| < TWO_POW_63`
// converts to `Long` without saturation or hitting `Long.MIN_VALUE`.
internal const val TWO_POW_63: Double = 9_223_372_036_854_775_808.0

// Every integer of at most 15 decimal digits fits below `2⁵³` and converts to binary64 without rounding.
internal const val MAX_EXACT_DECIMAL_DIGITS: Int = 15

// `10⁰..10²²`: every power of ten exact in binary64 (`5²² < 2⁵³ < 5²³`), enabling single-rounding decimal conversion.
internal val EXACT_DECIMAL_POWERS_OF_TEN: DoubleArray = doubleArrayOf(
    1e0, 1e1, 1e2, 1e3, 1e4, 1e5, 1e6, 1e7, 1e8, 1e9, 1e10, 1e11,
    1e12, 1e13, 1e14, 1e15, 1e16, 1e17, 1e18, 1e19, 1e20, 1e21, 1e22,
)
