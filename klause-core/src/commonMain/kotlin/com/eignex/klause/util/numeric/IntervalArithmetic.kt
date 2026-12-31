package com.eignex.klause.util.numeric

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.util.FloatInterval
import com.eignex.util.numbers.BigFraction
import kotlin.math.nextDown
import kotlin.math.nextUp

@InternalKlauseApi
fun BigFraction.outwardInterval(): FloatInterval? =
    enclosedBy { _, below, above -> finiteFloatInterval(below, above) }

@InternalKlauseApi
fun FloatInterval.outwardSum(other: FloatInterval): FloatInterval? = when {
    this == ZERO_FLOAT_INTERVAL -> other
    other == ZERO_FLOAT_INTERVAL -> this
    else -> finiteFloatInterval((lo + other.lo).nextDown(), (hi + other.hi).nextUp())
}

// The sum, which keeps a singleton when both operands are singletons and their sum does not round, so that opposite
// terms cancel to zero.
@InternalKlauseApi
fun FloatInterval.tightSum(other: FloatInterval): FloatInterval? {
    if (!isSingleton || !other.isSingleton) return outwardSum(other)
    val sum = lo + other.lo
    if (!sum.isFinite()) return null
    val tail = sumTail(lo, other.lo, sum)
    if (!tail.isFinite()) return outwardSum(other)
    return finiteFloatInterval(if (tail < 0.0) sum.nextDown() else sum, if (tail > 0.0) sum.nextUp() else sum)
}

@InternalKlauseApi
fun FloatInterval.outwardProduct(other: FloatInterval): FloatInterval? {
    if (this == ZERO_FLOAT_INTERVAL || other == ZERO_FLOAT_INTERVAL) return ZERO_FLOAT_INTERVAL
    if (this == ONE_FLOAT_INTERVAL) return other
    if (other == ONE_FLOAT_INTERVAL) return this
    val lowerLower = lo * other.lo
    val lowerUpper = lo * other.hi
    val upperLower = hi * other.lo
    val upperUpper = hi * other.hi
    return finiteFloatInterval(minOf(lowerLower, lowerUpper, upperLower, upperUpper).nextDown(),
        maxOf(lowerLower, lowerUpper, upperLower, upperUpper).nextUp())
}

@InternalKlauseApi
fun finiteFloatInterval(lower: Double, upper: Double): FloatInterval? =
    if (lower.isFinite() && upper.isFinite() && lower <= upper) FloatInterval(lower, upper) else null

private val ZERO_FLOAT_INTERVAL = FloatInterval(0.0, 0.0)
private val ONE_FLOAT_INTERVAL = FloatInterval(1.0, 1.0)
