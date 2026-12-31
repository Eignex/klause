package com.eignex.klause.arithmetic.nonlinear

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.util.FloatInterval
import com.eignex.klause.util.outwardAddLower
import com.eignex.klause.util.outwardAddUpper
import kotlin.math.abs
import kotlin.math.nextDown
import kotlin.math.nextUp
import kotlin.math.sqrt

/**
 * Closed or open-sided real interval `[lower, upper]` over binary64 doubles.
 * Outward arithmetic preserves mathematical containment by directing lower bounds toward `-Infinity`
 * and upper bounds toward `+Infinity`.
 */
@InternalKlauseApi
data class RealBox(
    val lower: Double = Double.NEGATIVE_INFINITY,
    val upper: Double = Double.POSITIVE_INFINITY,
) : OperandBox<RealBox> {
    override val isEmpty: Boolean get() = lower.isNaN() || upper.isNaN() || lower > upper
    override val isBounded: Boolean get() = !isEmpty && lower.isFinite() && upper.isFinite()
    override val isPoint: Boolean get() = lower == upper && lower.isFinite()
    override val isZero: Boolean get() = lower == 0.0 && upper == 0.0
    override val containsZero: Boolean get() = 0.0 in this
    override val isPositive: Boolean get() = !isEmpty && lower > 0.0
    override val isNegative: Boolean get() = !isEmpty && upper < 0.0
    override val isNonnegative: Boolean get() = !isEmpty && lower >= 0.0
    override val isNonpositive: Boolean get() = !isEmpty && upper <= 0.0
    val width: Double get() = if (isEmpty) 0.0 else upper - lower

    fun midpoint(): Double = lower * 0.5 + upper * 0.5

    operator fun contains(value: Double): Boolean = !isEmpty && value >= lower && value <= upper

    override fun isBelow(other: RealBox): Boolean = upper < other.lower

    override fun intersect(other: RealBox): RealBox {
        if (isEmpty || other.isEmpty) return EMPTY
        val lo = maxOf(lower, other.lower)
        val hi = minOf(upper, other.upper)
        return if (lo > hi) EMPTY else RealBox(lo, hi)
    }

    override fun hull(other: RealBox): RealBox = when {
        isEmpty -> other
        other.isEmpty -> this
        else -> RealBox(minOf(lower, other.lower), maxOf(upper, other.upper))
    }

    override fun negate(): RealBox = if (isEmpty) EMPTY else RealBox(-upper, -lower)

    override fun openAbove(): RealBox = if (isEmpty) EMPTY else RealBox(lower, Double.POSITIVE_INFINITY)

    override fun openBelow(): RealBox = if (isEmpty) EMPTY else RealBox(Double.NEGATIVE_INFINITY, upper)

    override fun magnitude(): RealBox = if (isEmpty) EMPTY else RealBox(nearestMagnitude(), farthestMagnitude())

    override fun minWith(other: RealBox): RealBox = RealBox(minOf(lower, other.lower), minOf(upper, other.upper))

    override fun maxWith(other: RealBox): RealBox = RealBox(maxOf(lower, other.lower), maxOf(upper, other.upper))

    fun plusOutward(other: RealBox): RealBox {
        if (isEmpty || other.isEmpty) return EMPTY
        val lo = outwardAddLower(lower, other.lower)
        val hi = outwardAddUpper(upper, other.upper)
        return RealBox(lo, hi)
    }

    fun minusOutward(other: RealBox): RealBox = plusOutward(other.negate())

    fun timesOutward(other: RealBox): RealBox {
        if (isEmpty || other.isEmpty) return EMPTY
        if (isZero || other.isZero) return ZERO
        return overCorners(other, ::productLower, ::productUpper)
    }

    /** The range over the four endpoint pairs of an operation that is monotone in each operand. */
    inline fun overCorners(
        other: RealBox,
        down: (Double, Double) -> Double,
        up: (Double, Double) -> Double,
    ): RealBox = if (lower == upper || other.lower == other.upper) {
        // A fixed operand leaves only the two diagonal pairs distinct.
        RealBox(
            minOf(down(lower, other.lower), down(upper, other.upper)),
            maxOf(up(lower, other.lower), up(upper, other.upper)),
        )
    } else RealBox(
        minOf(
            down(lower, other.lower), down(lower, other.upper), down(upper, other.lower), down(upper, other.upper),
        ),
        maxOf(up(lower, other.lower), up(lower, other.upper), up(upper, other.lower), up(upper, other.upper)),
    )

    fun nearestMagnitude(): Double = when {
        lower > 0.0 -> lower
        upper < 0.0 -> -upper
        else -> 0.0
    }

    fun farthestMagnitude(): Double = maxOf(abs(lower), abs(upper))

    fun squareOutward(): RealBox {
        if (isEmpty) return EMPTY
        val near = nearestMagnitude()
        val far = farthestMagnitude()
        val lo = if (near == 0.0) 0.0 else productLower(near, near).coerceAtLeast(0.0)
        val hi = productUpper(far, far)
        return RealBox(lo, hi)
    }

    fun sqrtOutward(): RealBox {
        val nonneg = intersect(NONNEGATIVE)
        if (nonneg.isEmpty) return EMPTY
        val lo = if (nonneg.lower == 0.0) 0.0 else sqrt(nonneg.lower).nextDown().coerceAtLeast(0.0)
        val hi = if (nonneg.upper == Double.POSITIVE_INFINITY) Double.POSITIVE_INFINITY else sqrt(nonneg.upper).nextUp()
        return RealBox(lo, hi)
    }

    @InternalKlauseApi
    companion object {
        val ENTIRE = RealBox(Double.NEGATIVE_INFINITY, Double.POSITIVE_INFINITY)
        val EMPTY = RealBox(Double.POSITIVE_INFINITY, Double.NEGATIVE_INFINITY)
        val ZERO = RealBox(0.0, 0.0)
        val ONE = RealBox(1.0, 1.0)
        val NONNEGATIVE = RealBox(0.0, Double.POSITIVE_INFINITY)
        val UNIT = RealBox(-1.0, 1.0)

        fun point(value: Double): RealBox = if (value.isFinite()) RealBox(value, value) else EMPTY

        fun fromFloatInterval(interval: FloatInterval): RealBox = RealBox(interval.lo, interval.hi)
    }
}

@InternalKlauseApi
fun productLower(a: Double, b: Double): Double = roundedProduct(a, b) { it.nextDown() }

@InternalKlauseApi
fun productUpper(a: Double, b: Double): Double = roundedProduct(a, b) { it.nextUp() }

internal fun divideLower(a: Double, b: Double): Double =
    outwardQuotient(a, b, Double.NEGATIVE_INFINITY) { it.nextDown() }

@InternalKlauseApi
fun divideUpper(a: Double, b: Double): Double =
    outwardQuotient(a, b, Double.POSITIVE_INFINITY) { it.nextUp() }

private inline fun roundedProduct(a: Double, b: Double, round: (Double) -> Double): Double = when {
    a == 0.0 || b == 0.0 -> 0.0
    !a.isFinite() || !b.isFinite() -> if ((a > 0.0) == (b > 0.0)) Double.POSITIVE_INFINITY else Double.NEGATIVE_INFINITY
    a == 1.0 -> b
    b == 1.0 -> a
    a == -1.0 -> -b
    b == -1.0 -> -a
    else -> round(a * b)
}

private inline fun outwardQuotient(a: Double, b: Double, outward: Double, round: (Double) -> Double): Double {
    require(b != 0.0)
    return when {
        a == 0.0 -> 0.0
        !b.isFinite() -> if (a.isFinite()) 0.0 else outward
        !a.isFinite() -> if ((a > 0.0) == (b > 0.0)) Double.POSITIVE_INFINITY else Double.NEGATIVE_INFINITY
        b == 1.0 -> a
        b == -1.0 -> -a
        else -> round(a / b)
    }
}

/**
 * Valid affine inequality over an operator's operands and result:
 * `sum_k argCoeffs[k] * x[argIndices[k]] + resultCoeff * y <= rhs` (or strict `<` when [strict]).
 */
@InternalKlauseApi
class NumericalLinearCut(
    val argIndices: IntArray,
    val argCoeffs: DoubleArray,
    val resultCoeff: Double,
    val rhs: Double,
    val strict: Boolean = false,
) {
    init {
        require(argIndices.size == argCoeffs.size)
    }

    fun isFinite(): Boolean = rhs.isFinite() && resultCoeff.isFinite() && argCoeffs.all { it.isFinite() }

    /** Residual violation `lhs - rhs` at ([args], [result]); positive means violated. */
    fun violation(args: DoubleArray, result: Double): Double {
        var lhs = resultCoeff * result
        for (i in argIndices.indices) lhs += argCoeffs[i] * args[argIndices[i]]
        return lhs - rhs
    }
}
