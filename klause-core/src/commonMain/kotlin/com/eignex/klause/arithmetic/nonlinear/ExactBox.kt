package com.eignex.klause.arithmetic.nonlinear

import com.eignex.klause.InternalKlauseApi
import com.eignex.util.numbers.BigFraction

// Closed or open-sided exact rational interval `[lower, upper]` (`null` denotes an unbounded side).
@InternalKlauseApi
data class ExactBox(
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

    @InternalKlauseApi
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

// Exact rational affine inequality over an operator's operands and result:
// `sum_k argCoeffs[k] * x[argIndices[k]] + resultCoeff * y <= rhs` (or strict `<` when `strict`).
@InternalKlauseApi
class ExactLinearCut(
    val argIndices: IntArray,
    val argCoeffs: List<BigFraction>,
    val resultCoeff: BigFraction,
    val rhs: BigFraction,
    val strict: Boolean = false,
) {
    init {
        require(argIndices.size == argCoeffs.size)
    }

    // Exact signed residual `lhs - rhs` at (args, result); positive means violated.
    fun residual(args: List<BigFraction>, result: BigFraction): BigFraction {
        var lhs = resultCoeff * result
        for (i in argIndices.indices) lhs += argCoeffs[i] * args[argIndices[i]]
        return lhs - rhs
    }
}
