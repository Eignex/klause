package com.eignex.klause.util

import kotlin.math.abs
import kotlin.math.ceil
import kotlin.math.floor
import kotlin.math.nextDown

// Error-free transformations of binary64: Knuth's TwoSum (The Art of Computer Programming, Vol. 2, §4.2.2) and
// Dekker's TwoProduct over a Veltkamp split (T. J. Dekker, A floating-point technique for extending the available
// precision, Numer. Math. 18, 1971, https://doi.org/10.1007/BF01397083), since common code has no fused multiply-add.

// What rounding took from `sum = a + b`, exactly, or NaN when the sum overflows.
internal fun sumTail(a: Double, b: Double, sum: Double): Double {
    val virtual = sum - a
    return (a - (sum - virtual)) + (b - virtual)
}

// What rounding took from `product = a * b`, exactly, or NaN when the split overflows or the tail may underflow.
internal fun productTail(a: Double, b: Double, product: Double): Double {
    if (a == 0.0 || b == 0.0) return 0.0
    if (abs(product) < MIN_ERROR_FREE_PRODUCT) return Double.NaN
    val aScaled = VELTKAMP_SPLIT * a
    val bScaled = VELTKAMP_SPLIT * b
    val aHigh = aScaled - (aScaled - a)
    val bHigh = bScaled - (bScaled - b)
    val aLow = a - aHigh
    val bLow = b - bHigh
    val tail = ((aHigh * bHigh - product) + aHigh * bLow + aLow * bHigh) + aLow * bLow
    return if (tail.isFinite()) tail else Double.NaN
}

// Whether `a + b` is exactly [sum]. False also when the sum overflows.
internal fun isExactSum(a: Double, b: Double, sum: Double): Boolean = sum == a + b && sumTail(a, b, sum) == 0.0

// Whether `a * b` is exactly [product]. False also outside the range of [productTail].
internal fun isExactProduct(a: Double, b: Double, product: Double): Boolean =
    product == a * b && productTail(a, b, product) == 0.0

// A lower bound on `a + b`, exact whenever binary64 holds the sum.
internal fun sumDown(a: Double, b: Long): Double {
    if (b == 0L || !a.isFinite()) return a
    val low = if (b in -MAX_EXACT_INTEGER..MAX_EXACT_INTEGER) b.toDouble() else b.toDouble().nextDown()
    val sum = a + low
    if (!sum.isFinite()) return Double.NEGATIVE_INFINITY
    return if (sumTail(a, low, sum) < 0.0) sum.nextDown() else sum
}

// Whether `this <= bound`, where converting [bound] to binary64 could round it past this value.
internal fun Double.isAtMost(bound: Long): Boolean = this < TWO_POW_63 && ceil(this).toLong() <= bound

// Whether `this >= bound`, where converting [bound] to binary64 could round it past this value.
internal fun Double.isAtLeast(bound: Long): Boolean = this >= -TWO_POW_63 && floor(this).toLong() >= bound

// Whether binary64 holds this integer. The saturating `Double.toLong` would hide `2⁶³ − 1` rounding up.
internal fun Long.isExactDouble(): Boolean = toDouble().let { it < TWO_POW_63 && it.toLong() == this }

// This value truncated toward zero, or null past `Long`.
internal fun Double.toLongOrNull(): Long? = if (this >= -TWO_POW_63 && this < TWO_POW_63) toLong() else null

// The integer `value` holds, or null when it holds none strictly between `-2⁶³` and `2⁶³`.
internal fun exactLongOrNull(value: Double): Long? =
    if (!value.isFinite() || value != floor(value) || abs(value) >= TWO_POW_63) null else value.toLong()
