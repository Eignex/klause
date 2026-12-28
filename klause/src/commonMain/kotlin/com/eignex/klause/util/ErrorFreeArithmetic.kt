package com.eignex.klause.util

import kotlin.math.abs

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
