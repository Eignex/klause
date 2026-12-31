package com.eignex.klause.solver.validation

import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.ir.absoluteRowSlack
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.MeasuredReal
import com.eignex.klause.util.RationalInterval
import com.eignex.klause.util.stoppedAfter
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.isZero
import com.eignex.util.numbers.shr
import com.eignex.util.numbers.toLong

internal enum class BandSide { LOWER, UPPER }

internal sealed interface EnclosureBandCheck {
    data class Accepted(val maxViolation: BigFraction) : EnclosureBandCheck
    data class Rejected(val side: BandSide, val bound: BigFraction, val leastViolation: BigFraction) :
        EnclosureBandCheck
    data class Indeterminate(val side: BandSide, val bound: BigFraction) : EnclosureBandCheck
}

// Exact rational tolerance policy shared by source and format witness checkers. Zero tolerances are exact; otherwise
// bounds admit `max(absolute, relative * abs(bound))`, and a row reads the absolute part at its equilibrated scale
// and the relative part against its bound and term magnitude.
internal class RationalTolerance(val absolute: BigFraction, val relative: BigFraction) {
    val isExact: Boolean get() = absolute.isZero && relative.isZero

    fun rowSlack(exponent: Int): BigFraction = absoluteRowSlack(absolute, exponent)

    fun slack(
        bound: BigFraction,
        magnitude: BigFraction = BigFraction.ZERO,
        floor: BigFraction = absolute,
    ): BigFraction {
        if (relative.isZero) return floor
        val scale = maxOf(bound.abs(), magnitude)
        return maxOf(floor, relative * scale)
    }

    fun withinBound(bound: BigFraction?, miss: BigFraction): Boolean = bound == null || miss <= slack(bound)

    fun atBound(value: BigFraction, bound: BigFraction?): Boolean =
        bound != null && (value - bound).abs() <= slack(bound)

    // Checks `[least, greatest]` against `[lower, upper]` under row-shifted slack (point when `least == greatest`).
    @Suppress("LongParameterList", "ReturnCount")
    fun checkBand(
        least: BigFraction,
        greatest: BigFraction,
        lower: BigFraction?,
        upper: BigFraction?,
        floor: BigFraction = absolute,
        offset: BigFraction = BigFraction.ZERO,
        magnitude: BigFraction = BigFraction.ZERO,
    ): EnclosureBandCheck {
        var violation = BigFraction.ZERO
        fun checkSide(side: BandSide, bound: BigFraction, leastMiss: BigFraction, greatestMiss: BigFraction):
            EnclosureBandCheck? {
            val allowed = slack(bound - offset, magnitude, floor)
            if (leastMiss > allowed) return EnclosureBandCheck.Rejected(side, bound, leastMiss)
            if (greatestMiss > allowed) return EnclosureBandCheck.Indeterminate(side, bound)
            if (greatestMiss > violation) violation = greatestMiss
            return null
        }
        lower?.let { checkSide(BandSide.LOWER, it, it - greatest, it - least) }?.let { return it }
        upper?.let { checkSide(BandSide.UPPER, it, least - it, greatest - it) }?.let { return it }
        return EnclosureBandCheck.Accepted(violation)
    }

    // Relative-only band `{x : |v - x| <= r * (|v| + |x|)}` for `0 < r < 1`.
    fun relativeValueBand(value: BigFraction): RationalInterval {
        val plus = BigFraction.ONE + relative
        val minus = BigFraction.ONE - relative
        val first = value * minus * plus.reciprocal()
        val second = value * plus * minus.reciprocal()
        return if (first <= second) RationalInterval(first, second) else RationalInterval(second, first)
    }

    // Exact acceptance interval `{x : |v - x| <= max(a, r * (|v| + |x|))}`; null when `r >= 1` accepts all reals.
    fun acceptanceBand(value: BigFraction): RationalInterval? {
        if (relative >= BigFraction.ONE) return null
        val absLower = value - absolute
        val absUpper = value + absolute
        if (relative.isZero || value.isZero) return RationalInterval(absLower, absUpper)
        val rel = relativeValueBand(value)
        return RationalInterval(minOf(absLower, rel.lower), maxOf(absUpper, rel.upper))
    }

    companion object {
        val EXACT = RationalTolerance(BigFraction.ZERO, BigFraction.ZERO)

        fun of(policy: SourceTolerance?): RationalTolerance =
            if (policy == null || policy.isExact) EXACT
            else RationalTolerance(policy.absolute.fraction(), policy.relative.fraction())

        fun of(absolute: Double, relative: Double): RationalTolerance = RationalTolerance(
            BigFraction.ofDouble(absolute) ?: BigFraction.ZERO,
            BigFraction.ofDouble(relative) ?: BigFraction.ZERO,
        )
    }
}

// Binary64 measured tolerance policy shared by numerical source witness checkers and captured-real verification.
internal class MeasuredTolerance(policy: SourceTolerance?) {
    val absolute: MeasuredReal = policy?.absolute?.measured ?: MeasuredReal.ZERO
    val relative: MeasuredReal = policy?.relative?.measured ?: MeasuredReal.ZERO
    val readsRelative: Boolean = relative.measuredSign() > 0
    val relativeCoversAll: Boolean = relative >= MeasuredReal.ONE

    fun rowSlack(exponent: Int): MeasuredReal = if (exponent == 0) absolute else absolute.scaled(-exponent)

    fun slack(
        bound: MeasuredReal,
        magnitude: MeasuredReal = MeasuredReal.ZERO,
        exponent: Int = 0,
        exact: Boolean = false,
    ): MeasuredReal {
        if (exact) return MeasuredReal.ZERO
        val floor = rowSlack(exponent)
        return when {
            !readsRelative -> floor
            !bound.isDecided || !magnitude.isDecided || !floor.isDecided -> MeasuredReal.UNDECIDED
            else -> {
                val boundMagnitude = bound.magnitude()
                val scale = if (boundMagnitude > magnitude) boundMagnitude else magnitude
                val scaled = relative * scale
                when {
                    !scaled.isDecided -> MeasuredReal.UNDECIDED
                    floor > scaled -> floor
                    else -> scaled
                }
            }
        }
    }

    fun residualSlack(result: MeasuredReal, expected: MeasuredReal, exact: Boolean = false): MeasuredReal =
        slack(MeasuredReal.ZERO, result.magnitude() + expected.magnitude(), exact = exact)

    // Slack on `numerator - divisor * quotient = 0` representing `quotient = numerator / divisor`:
    // scales the absolute part by `min(1, |divisor|)` so tiny divisors keep the quotient within tolerance.
    fun quotientResidualSlack(
        numerator: MeasuredReal,
        product: MeasuredReal,
        divisor: MeasuredReal,
        exact: Boolean = false,
    ): MeasuredReal {
        if (exact) return MeasuredReal.ZERO
        val divisorMag = divisor.magnitude()
        if (!divisorMag.isDecided) return MeasuredReal.UNDECIDED
        val scale = if (divisorMag < MeasuredReal.ONE) divisorMag else MeasuredReal.ONE
        val floor = absolute * scale
        val magnitude = if (readsRelative) numerator.magnitude() + product.magnitude() else MeasuredReal.ZERO
        return when {
            !readsRelative -> floor
            !magnitude.isDecided || !floor.isDecided -> MeasuredReal.UNDECIDED
            else -> {
                val scaled = relative * magnitude
                when {
                    !scaled.isDecided -> MeasuredReal.UNDECIDED
                    floor > scaled -> floor
                    else -> scaled
                }
            }
        }
    }
}

internal inline fun <V : Any, M : Any> bandViolation(
    value: V,
    lower: V?,
    upper: V?,
    zeroMiss: M,
    largerMiss: (M, M) -> M,
    subtract: (V, V) -> V,
    sideMiss: (miss: V, bound: V) -> M?,
): M? {
    val low = lower?.let { sideMiss(subtract(it, value), it) ?: return null }
    val high = upper?.let { sideMiss(subtract(value, it), it) ?: return null }
    return largerMiss(low ?: zeroMiss, high ?: zeroMiss)
}

// Evaluates the three complementarity branches (body zero, active lower bound, active upper bound) and returns the
// smallest admitted branch violation, or null when no branch holds.
@Suppress("LongParameterList")
internal inline fun <V : Any, M : Any> complementarityBranchMiss(
    lower: V?,
    upper: V?,
    value: V,
    activity: V,
    order: Comparator<M>,
    subtract: (V, V) -> V,
    negate: (V) -> V,
    admitBodyZero: (V) -> M?,
    admitBound: (bound: V, endpoint: V, wrongSign: V) -> M?,
): M? {
    var best = admitBodyZero(activity)
    if (lower != null) {
        val candidate = admitBound(lower, subtract(value, lower), negate(activity))
        val current = best
        if (candidate != null && (current == null || order.compare(candidate, current) < 0)) best = candidate
    }
    if (upper != null) {
        val candidate = admitBound(upper, subtract(upper, value), activity)
        val current = best
        if (candidate != null && (current == null || order.compare(candidate, current) < 0)) best = candidate
    }
    return best
}

// The extreme of measured values lies within the largest of their errors of the measured extreme.
internal fun measuredExtremum(values: List<MeasuredReal>, maximum: Boolean): MeasuredReal {
    val best = values.reduce { acc, v -> if (if (maximum) v > acc else v < acc) v else acc }
    val error = values.maxOf { it.error }
    return if (error == best.error) best else best + MeasuredReal.within(-error, error)
}

internal fun measuredDistinct(values: List<MeasuredReal>): Boolean? {
    val ordered = values.sorted()
    val signs = ordered.zipWithNext { left, right -> MeasuredReal.Sum().add(right).add(-left).settled().sign() }
    return if (signs.any { it == 0 }) false else if (signs.any { it == null }) null else true
}

internal fun boundedWitnessOperands(left: BigFraction, right: BigFraction, stop: ExecutionControl): Boolean {
    val width = left.numeratorBitLength().toLong() + left.denominatorBitLength() +
        right.numeratorBitLength() + right.denominatorBitLength()
    return !stop.stoppedAfter(width) && width <= Int.MAX_VALUE
}

internal inline fun <T> bigIntPower(
    base: T,
    degree: BigInt,
    one: T,
    step: () -> Boolean,
    multiply: (T, T) -> T?,
): T? {
    var exponent = degree
    var power = base
    var value = one
    while (!exponent.isZero()) {
        if (step()) return null
        if ((exponent.toLong() and 1L) != 0L) value = multiply(value, power) ?: return null
        exponent = exponent shr 1
        if (!exponent.isZero()) power = multiply(power, power) ?: return null
    }
    return value
}
