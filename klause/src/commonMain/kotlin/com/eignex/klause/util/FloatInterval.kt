package com.eignex.klause.util

import com.eignex.util.numbers.BigFraction
import kotlin.math.nextDown
import kotlin.math.nextUp

/**
 * Closed real interval `[lo, hi]` over IEEE-754 doubles, declaring a float variable's range.
 *
 * Compilation lowers each float onto an integer bucket index over this interval (or an LP-only real
 * column), so the interval is approximated with finite resolution and solutions may lie within rounding
 * error of the bound.
 */
data class FloatInterval(
    /** Inclusive lower bound. */
    val lo: Double,
    /** Inclusive upper bound. */
    val hi: Double,
) {
    init {
        require(lo.isFinite() && hi.isFinite()) {
            "FloatInterval bounds must be finite, got [$lo, $hi]"
        }
        require(lo <= hi) {
            "FloatInterval requires lo ≤ hi, got [$lo, $hi]"
        }
    }

    /** Interval width, `hi - lo`. */
    val width: Double get() = hi - lo

    /** True iff the interval is a single point. */
    val isSingleton: Boolean get() = lo == hi

    /** True iff `v` lies in `[lo, hi]`. */
    operator fun contains(v: Double): Boolean = v in lo..hi
}

internal fun BigFraction.outwardInterval(): FloatInterval? {
    val value = toDouble()
    val rounded = BigFraction.ofDouble(value) ?: return null
    return finiteFloatInterval(if (rounded > this) value.nextDown() else value,
        if (rounded < this) value.nextUp() else value)
}

internal fun FloatInterval.outwardSum(other: FloatInterval): FloatInterval? = when {
    this == ZERO_FLOAT_INTERVAL -> other
    other == ZERO_FLOAT_INTERVAL -> this
    else -> finiteFloatInterval((lo + other.lo).nextDown(), (hi + other.hi).nextUp())
}

internal fun FloatInterval.outwardProduct(other: FloatInterval): FloatInterval? {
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

internal fun finiteFloatInterval(lower: Double, upper: Double): FloatInterval? =
    if (lower.isFinite() && upper.isFinite() && lower <= upper) FloatInterval(lower, upper) else null

private val ZERO_FLOAT_INTERVAL = FloatInterval(0.0, 0.0)
private val ONE_FLOAT_INTERVAL = FloatInterval(1.0, 1.0)
