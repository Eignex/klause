package com.eignex.klause.arithmetic.nonlinear

import com.eignex.klause.arithmetic.transcendental.RationalEnclosure
import com.eignex.klause.util.FloatInterval
import com.eignex.util.numbers.BigFraction
import kotlin.math.abs
import kotlin.math.nextDown
import kotlin.math.nextUp
import kotlin.math.sqrt

/**
 * Closed or open-sided real interval `[lower, upper]` over binary64 doubles.
 * Outward arithmetic preserves mathematical containment by directing lower bounds toward `-Infinity`
 * and upper bounds toward `+Infinity`.
 */
internal data class RealBox(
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

internal fun outwardAddLower(a: Double, b: Double): Double =
    outwardSum(a, b, Double.NEGATIVE_INFINITY) { it.nextDown() }

internal fun outwardAddUpper(a: Double, b: Double): Double =
    outwardSum(a, b, Double.POSITIVE_INFINITY) { it.nextUp() }

internal fun productLower(a: Double, b: Double): Double = roundedProduct(a, b) { it.nextDown() }

internal fun productUpper(a: Double, b: Double): Double = roundedProduct(a, b) { it.nextUp() }

internal fun divideLower(a: Double, b: Double): Double =
    outwardQuotient(a, b, Double.NEGATIVE_INFINITY) { it.nextDown() }

internal fun divideUpper(a: Double, b: Double): Double =
    outwardQuotient(a, b, Double.POSITIVE_INFINITY) { it.nextUp() }

// `outward` is the infinity the result rounds toward; it decides every indeterminate form.
private inline fun outwardSum(a: Double, b: Double, outward: Double, round: (Double) -> Double): Double = when {
    a == outward || b == outward -> outward
    a == -outward || b == -outward -> -outward
    a == 0.0 -> b
    b == 0.0 -> a
    a == -b -> 0.0
    else -> round(a + b)
}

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
 * Closed or open-sided exact rational interval `[lower, upper]` (`null` denotes an unbounded side).
 */
internal data class ExactBox(
    val lower: BigFraction? = null,
    val upper: BigFraction? = null,
    val empty: Boolean = false,
) : OperandBox<ExactBox> {
    override val isEmpty: Boolean get() = empty || (lower != null && upper != null && lower > upper)
    override val isBounded: Boolean get() = !isEmpty && lower != null && upper != null
    override val isPoint: Boolean get() = isBounded && lower == upper
    override val isZero: Boolean get() = isPoint && lower == BigFraction.ZERO
    override val containsZero: Boolean get() = BigFraction.ZERO in this
    override val isPositive: Boolean get() = !isEmpty && lower != null && lower.signum() > 0
    override val isNegative: Boolean get() = !isEmpty && upper != null && upper.signum() < 0
    override val isNonnegative: Boolean get() = !isEmpty && lower != null && lower.signum() >= 0
    override val isNonpositive: Boolean get() = !isEmpty && upper != null && upper.signum() <= 0

    operator fun contains(value: BigFraction): Boolean =
        !isEmpty && (lower == null || value >= lower) && (upper == null || value <= upper)

    fun toEnclosure(): RationalEnclosure? =
        if (isBounded) RationalEnclosure(checkNotNull(lower), checkNotNull(upper)) else null

    override fun isBelow(other: ExactBox): Boolean = upper != null && other.lower != null && upper < other.lower

    override fun intersect(other: ExactBox): ExactBox {
        if (isEmpty || other.isEmpty) return EMPTY
        val lo = when {
            lower == null -> other.lower
            other.lower == null -> lower
            lower >= other.lower -> lower
            else -> other.lower
        }
        val hi = when {
            upper == null -> other.upper
            other.upper == null -> upper
            upper <= other.upper -> upper
            else -> other.upper
        }
        return if (lo != null && hi != null && lo > hi) EMPTY else ExactBox(lo, hi)
    }

    override fun hull(other: ExactBox): ExactBox = when {
        isEmpty -> other
        other.isEmpty -> this
        else -> ExactBox(
            lower = if (lower == null ||
                other.lower == null) null else if (lower <= other.lower) lower else other.lower,
            upper = if (upper == null ||
                other.upper == null) null else if (upper >= other.upper) upper else other.upper,
        )
    }

    private fun nearestMagnitude(): BigFraction = when {
        lower != null && lower > BigFraction.ZERO -> lower
        upper != null && upper < BigFraction.ZERO -> upper.negated()
        else -> BigFraction.ZERO
    }

    private fun farthestMagnitude(): BigFraction? {
        if (lower == null || upper == null) return null
        val a = lower.abs()
        val b = upper.abs()
        return if (a >= b) a else b
    }

    override fun negate(): ExactBox = if (isEmpty) EMPTY else ExactBox(upper?.negated(), lower?.negated())

    // The box times a nonzero [factor].
    fun scaledBy(factor: BigFraction): ExactBox = when {
        isEmpty -> EMPTY
        factor.signum() > 0 -> ExactBox(lower?.times(factor), upper?.times(factor))
        else -> ExactBox(upper?.times(factor), lower?.times(factor))
    }

    // The least box around the integers of this one.
    fun integers(): ExactBox = if (isEmpty) EMPTY else ExactBox(lower?.ceil(), upper?.floor())

    override fun openAbove(): ExactBox = if (isEmpty) EMPTY else ExactBox(lower, null)

    override fun openBelow(): ExactBox = if (isEmpty) EMPTY else ExactBox(null, upper)

    override fun magnitude(): ExactBox = if (isEmpty) EMPTY else ExactBox(nearestMagnitude(), farthestMagnitude())

    override fun minWith(other: ExactBox): ExactBox = ExactBox(
        lower = when {
            lower == null || other.lower == null -> null
            lower <= other.lower -> lower
            else -> other.lower
        },
        upper = if (upper == null || (other.upper != null && other.upper < upper)) other.upper else upper,
    )

    override fun maxWith(other: ExactBox): ExactBox = negate().minWith(other.negate()).negate()

    companion object {
        val ENTIRE = ExactBox(null, null)
        val EMPTY = ExactBox(null, null, empty = true)
        val ZERO = ExactBox(BigFraction.ZERO, BigFraction.ZERO)
        val ONE = ExactBox(BigFraction.ONE, BigFraction.ONE)
        val NONNEGATIVE = ExactBox(BigFraction.ZERO, null)
        val UNIT = ExactBox(BigFraction.MINUS_ONE, BigFraction.ONE)

        fun point(value: BigFraction): ExactBox = ExactBox(value, value)

        fun fromEnclosure(enclosure: RationalEnclosure): ExactBox = ExactBox(enclosure.lower, enclosure.upper)
    }
}

/**
 * Valid affine inequality over an operator's operands and result:
 * `sum_k argCoeffs[k] * x[argIndices[k]] + resultCoeff * y <= rhs` (or strict `<` when [strict]).
 */
internal class NumericalLinearCut(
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

/**
 * Exact rational affine inequality over an operator's operands and result:
 * `sum_k argCoeffs[k] * x[argIndices[k]] + resultCoeff * y <= rhs` (or strict `<` when [strict]).
 */
internal class ExactLinearCut(
    val argIndices: IntArray,
    val argCoeffs: List<BigFraction>,
    val resultCoeff: BigFraction,
    val rhs: BigFraction,
    val strict: Boolean = false,
) {
    init {
        require(argIndices.size == argCoeffs.size)
    }

    /** Exact signed residual `lhs - rhs` at ([args], [result]); positive means violated. */
    fun residual(args: List<BigFraction>, result: BigFraction): BigFraction {
        var lhs = resultCoeff * result
        for (i in argIndices.indices) lhs += argCoeffs[i] * args[argIndices[i]]
        return lhs - rhs
    }
}
