package com.eignex.klause.util.numeric

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.util.EXPONENT_BIAS
import com.eignex.klause.util.MAX_EXACT_INTEGER
import com.eignex.klause.util.MAX_EXACT_INTEGER_DOUBLE
import com.eignex.klause.util.MIN_ERROR_FREE_PRODUCT
import com.eignex.klause.util.SIGNIFICAND_BITS
import com.eignex.klause.util.SIGNIFICAND_MASK
import com.eignex.klause.util.TWO_POW_63
import com.eignex.klause.util.VELTKAMP_SPLIT
import kotlin.math.abs
import kotlin.math.ceil
import kotlin.math.floor
import kotlin.math.nextDown
import kotlin.math.nextUp

// Error-free transformations of binary64: Knuth's TwoSum (The Art of Computer Programming, Vol. 2, §4.2.2) and
// Dekker's TwoProduct over a Veltkamp split (T. J. Dekker, A floating-point technique for extending the available
// precision, Numer. Math. 18, 1971, https://doi.org/10.1007/BF01397083), since common code has no fused multiply-add.

// What rounding took from `sum = a + b`, exactly, or NaN when the sum overflows.
@InternalKlauseApi
fun sumTail(a: Double, b: Double, sum: Double): Double {
    val virtual = sum - a
    if (virtual.isFinite()) return (a - (sum - virtual)) + (b - virtual)
    // When `sum` is finite and `sum - a` overflows, `|b| > |a|` holds, so `b` leads FastTwoSum.
    return if (sum.isFinite()) a - (sum - b) else Double.NaN
}

// What rounding took from `product = a * b`, exactly, or NaN when the split overflows or the tail may underflow.
@InternalKlauseApi
fun productTail(a: Double, b: Double, product: Double): Double {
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
@InternalKlauseApi
fun isExactSum(a: Double, b: Double, sum: Double): Boolean = sum == a + b && sumTail(a, b, sum) == 0.0

// Whether `a * b` is exactly [product]. False also outside the range of [productTail].
@InternalKlauseApi
fun isExactProduct(a: Double, b: Double, product: Double): Boolean =
    product == a * b && productTail(a, b, product) == 0.0

// Whether `a * b == c * d` in exact real arithmetic for finite binary64 operands.
// Normalizes each magnitude into `[1, 2)` by power-of-two scaling so Dekker's TwoProduct never overflows or underflows.
@InternalKlauseApi
fun exactProductEquals(a: Double, b: Double, c: Double, d: Double): Boolean = when {
    !a.isFinite() || !b.isFinite() || !c.isFinite() || !d.isFinite() -> false
    a == 0.0 || b == 0.0 || c == 0.0 || d == 0.0 -> (a == 0.0 || b == 0.0) && (c == 0.0 || d == 0.0)
    ((a < 0.0) != (b < 0.0)) != ((c < 0.0) != (d < 0.0)) -> false
    else -> exactPositiveProductEquals(abs(a), abs(b), abs(c), abs(d))
}

private fun exactPositiveProductEquals(a: Double, b: Double, c: Double, d: Double): Boolean {
    val delta = (exactBinaryExponent(a) + exactBinaryExponent(b)) -
        (exactBinaryExponent(c) + exactBinaryExponent(d))
    if (delta < -1 || delta > 1) return false
    val sigA = exactBinarySignificand(a)
    val sigB = exactBinarySignificand(b)
    val sigC = exactBinarySignificand(c)
    val sigD = exactBinarySignificand(d)
    val lhsA = if (delta == 1) 2.0 * sigA else sigA
    val rhsC = if (delta == -1) 2.0 * sigC else sigC
    val p1 = lhsA * sigB
    val p2 = rhsC * sigD
    return p1 == p2 && productTail(lhsA, sigB, p1) == productTail(rhsC, sigD, p2)
}

private const val EXACT_SUBNORMAL_LIFT_EXPONENT = 54
private const val EXACT_SUBNORMAL_LIFT = 18014398509481984.0
private const val UNIT_EXPONENT_BITS = EXPONENT_BIAS.toLong() shl SIGNIFICAND_BITS

private fun exactBinaryExponent(positive: Double): Int {
    val bits = positive.toRawBits()
    val exponent = (bits ushr SIGNIFICAND_BITS).toInt() - EXPONENT_BIAS
    if (exponent != -EXPONENT_BIAS) return exponent
    val liftedBits = (positive * EXACT_SUBNORMAL_LIFT).toRawBits()
    return (liftedBits ushr SIGNIFICAND_BITS).toInt() - EXPONENT_BIAS - EXACT_SUBNORMAL_LIFT_EXPONENT
}

private fun exactBinarySignificand(positive: Double): Double {
    val bits = positive.toRawBits()
    val normalizedBits = if ((bits ushr SIGNIFICAND_BITS).toInt() == 0) {
        (positive * EXACT_SUBNORMAL_LIFT).toRawBits()
    } else {
        bits
    }
    return Double.fromBits((normalizedBits and SIGNIFICAND_MASK) or UNIT_EXPONENT_BITS)
}

// Bounds on `a + b` and `a * b` that round only when binary64 cannot hold the result. An infinite result stays
// infinite in the direction of rounding and falls back to the largest finite magnitude against it.
@InternalKlauseApi
fun sumDown(a: Double, b: Double): Double {
    val sum = a + b
    return if (sumTail(a, b, sum) >= 0.0) sum else sum.nextDown()
}

@InternalKlauseApi
fun sumUp(a: Double, b: Double): Double {
    val sum = a + b
    return if (sumTail(a, b, sum) <= 0.0) sum else sum.nextUp()
}

internal fun productDown(a: Double, b: Double): Double {
    val product = a * b
    return if (productTail(a, b, product) >= 0.0) product else product.nextDown()
}

@InternalKlauseApi
fun productUp(a: Double, b: Double): Double {
    val product = a * b
    return if (productTail(a, b, product) <= 0.0) product else product.nextUp()
}

// Bounds on an integer that reached binary64 by rounding, which happens only from `2⁵³` on.
@InternalKlauseApi
fun Double.unroundedDown(): Double = if (abs(this) < MAX_EXACT_INTEGER_DOUBLE) this else nextDown()

@InternalKlauseApi
fun Double.unroundedUp(): Double = if (abs(this) < MAX_EXACT_INTEGER_DOUBLE) this else nextUp()

// Bounds on the term `a * b` of a row whose coefficient [a] may be such an integer.
@InternalKlauseApi
fun termDown(a: Double, b: Double): Double =
    productDown(if (b < 0.0) a.unroundedUp() else a.unroundedDown(), b)

@InternalKlauseApi
fun termUp(a: Double, b: Double): Double =
    productUp(if (b < 0.0) a.unroundedDown() else a.unroundedUp(), b)

// A lower bound on `a + b`, exact whenever binary64 holds the sum.
@InternalKlauseApi
fun sumDown(a: Double, b: Long): Double {
    if (b == 0L || !a.isFinite()) return a
    val low = if (b in -MAX_EXACT_INTEGER..MAX_EXACT_INTEGER) b.toDouble() else b.toDouble().nextDown()
    val sum = a + low
    if (!sum.isFinite()) return Double.NEGATIVE_INFINITY
    return if (sumTail(a, low, sum) < 0.0) sum.nextDown() else sum
}

// Whether `this <= bound`, where converting [bound] to binary64 could round it past this value.
@InternalKlauseApi
fun Double.isAtMost(bound: Long): Boolean = this < TWO_POW_63 && ceil(this).toLong() <= bound

// Whether `this >= bound`, where converting [bound] to binary64 could round it past this value.
@InternalKlauseApi
fun Double.isAtLeast(bound: Long): Boolean = this >= -TWO_POW_63 && floor(this).toLong() >= bound

// Whether binary64 holds this integer. The saturating `Double.toLong` would hide `2⁶³ − 1` rounding up.
@InternalKlauseApi
fun Long.isExactDouble(): Boolean = toDouble().let { it < TWO_POW_63 && it.toLong() == this }

// This value truncated toward zero, or null past `Long`.
@InternalKlauseApi
fun Double.toLongOrNull(): Long? = if (this >= -TWO_POW_63 && this < TWO_POW_63) toLong() else null

// The integer `value` holds, or null when it holds none strictly between `-2⁶³` and `2⁶³`.
@InternalKlauseApi
fun exactLongOrNull(value: Double): Long? =
    if (!value.isFinite() || value != floor(value) || abs(value) >= TWO_POW_63) null else value.toLong()
