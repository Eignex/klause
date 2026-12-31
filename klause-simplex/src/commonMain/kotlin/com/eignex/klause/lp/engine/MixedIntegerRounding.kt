package com.eignex.klause.lp.engine

import com.eignex.klause.InternalKlauseApi
import com.eignex.util.numbers.BigFraction
import kotlin.math.abs
import kotlin.math.floor
import kotlin.math.nextDown
import kotlin.math.nextUp

// The mixed-integer rounding function of a row `Σ a·z <= b` over `z >= 0`: `Σ round(a)·z <= rhs` holds at every
// point integral in the integral columns (Marchand and Wolsey, "Aggregation and mixed integer rounding to solve
// MIPs", Oper. Res. 49(3), 2001). Every coefficient is rounded down, which only relaxes the row.
@InternalKlauseApi
class NumericalRounding private constructor(
    val rhs: Double,
    private val fraction: Double,
    private val complementDown: Double,
    private val complementUp: Double,
) {
    fun round(a: Double, integral: Boolean): Double =
        if (!integral) {
            if (a < 0.0) (a / complementDown).nextDown() else 0.0
        } else {
            roundIntegral(a)
        }

    // Splits at the midpoint of [floor(a), floor(a) + 1] so the first subtraction is exact by Sterbenz's
    // lemma on both halves: `a - floor(a)` below the midpoint and `(floor(a) + 1) - a` above it.
    private fun roundIntegral(a: Double): Double {
        val whole = floor(a)
        if (!whole.isFinite() || a == whole) return whole
        return if (a <= whole + 0.5) {
            val part = a - whole
            if (part <= fraction) {
                whole
            } else {
                val extra = ((part - fraction).nextDown().coerceAtLeast(0.0) / complementUp).nextDown()
                if (extra > 0.0) (whole + extra).nextDown() else whole
            }
        } else {
            val gap = (whole + 1.0) - a
            if (gap >= complementDown) {
                whole
            } else {
                val reduction = (gap / complementDown).nextUp()
                maxOf(whole, ((whole + 1.0) - reduction).nextDown())
            }
        }
    }

    @InternalKlauseApi
    companion object {
        // Null when `b` is larger than `maxFloor` or within `minFraction` of an integer.
        fun of(b: Double, maxFloor: Double, minFraction: Double): NumericalRounding? {
            val whole = floor(b)
            if (!whole.isFinite() || abs(whole) > maxFloor || b == whole) return null
            val fraction: Double
            val complementDown: Double
            val complementUp: Double
            if (b <= whole + 0.5) {
                fraction = b - whole
                complementDown = (1.0 - fraction).nextDown()
                complementUp = (1.0 - fraction).nextUp()
            } else {
                val gap = (whole + 1.0) - b
                complementDown = gap.nextDown()
                complementUp = gap.nextUp()
                fraction = (1.0 - gap).nextUp()
            }
            return if (
                fraction <= minFraction ||
                fraction >= 1.0 - minFraction ||
                complementDown <= minFraction ||
                !complementUp.isFinite()
            ) {
                null
            } else {
                NumericalRounding(whole, fraction, complementDown, complementUp)
            }
        }
    }
}

// The exact counterpart of `NumericalRounding`.
@InternalKlauseApi
class ExactRounding private constructor(
    val rhs: BigFraction,
    private val fraction: BigFraction,
    private val maxBits: Int,
) {
    private val complementInverse = (BigFraction.ONE - fraction).reciprocal()

    // Null when the result is wider than `maxBits`.
    fun round(a: BigFraction, integral: Boolean): BigFraction? {
        val rounded = if (integral) {
            val whole = BigFraction.ofLong(a.floorLongOrNull() ?: return null)
            val part = a - whole
            if (part > fraction) whole + (part - fraction) * complementInverse else whole
        } else {
            if (a.signum() < 0) a * complementInverse else BigFraction.ZERO
        }
        return rounded.takeIf { it.maxBitLength() <= maxBits }
    }

    @InternalKlauseApi
    companion object {
        // Null when `b` is integral or its fractional part is wider than `maxBits`.
        fun of(b: BigFraction, maxBits: Int): ExactRounding? {
            val whole = BigFraction.ofLong(b.floorLongOrNull() ?: return null)
            val fraction = b - whole
            if (fraction.isZero || fraction.maxBitLength() > maxBits) return null
            return ExactRounding(whole, fraction, maxBits)
        }
    }
}

// Bounds of a column, rounded inward when it is integral. Null for an open side.
@InternalKlauseApi
fun ExactLpColumn.inwardLower(): BigFraction? = bounds.lower?.number?.value?.let {
    if (integral) it.ceilLongOrNull()?.let(BigFraction::ofLong) else it
}

@InternalKlauseApi
fun ExactLpColumn.inwardUpper(): BigFraction? = bounds.upper?.number?.value?.let {
    if (integral) it.floorLongOrNull()?.let(BigFraction::ofLong) else it
}
