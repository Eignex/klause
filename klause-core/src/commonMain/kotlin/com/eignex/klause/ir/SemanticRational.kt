package com.eignex.klause.ir

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.util.MAX_EXACT_INTEGER
import com.eignex.klause.util.numeric.MeasuredReal
import com.eignex.klause.util.toDoubleExactOrNull
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt

/** Normalized rational source-semantic metadata, independent of execution arithmetic types. */
class SemanticRational private constructor(
    private var fractionValue: BigFraction?,
    // Finite binary64 value (never -0.0) when this rational is exact in binary64, or NaN otherwise.
    @InternalKlauseApi
    val exactDoubleOrNaN: Double,
) : Comparable<SemanticRational> {
    /** Reduced signed numerator. */
    val numerator: BigInt get() = fraction().num

    /** Reduced positive denominator. */
    val denominator: BigInt get() = fraction().den

    override fun compareTo(other: SemanticRational): Int =
        if (!exactDoubleOrNaN.isNaN() && !other.exactDoubleOrNaN.isNaN()) {
            exactDoubleOrNaN.compareTo(other.exactDoubleOrNaN)
        } else {
            fraction().compareTo(other.fraction())
        }

    override fun equals(other: Any?): Boolean {
        if (this === other) return true
        if (other !is SemanticRational) return false
        if (!exactDoubleOrNaN.isNaN() && !other.exactDoubleOrNaN.isNaN()) {
            return exactDoubleOrNaN == other.exactDoubleOrNaN
        }
        return fraction() == other.fraction()
    }

    override fun hashCode(): Int = fraction().hashCode()

    @InternalKlauseApi
    val isExactDouble: Boolean get() = !exactDoubleOrNaN.isNaN()

    @InternalKlauseApi
    val isZero: Boolean get() = if (!exactDoubleOrNaN.isNaN()) exactDoubleOrNaN == 0.0 else fraction().isZero

    // Fixed per value; concurrent readers materialize equal fractions, so the last write wins harmlessly.
    @InternalKlauseApi
    fun fraction(): BigFraction =
        fractionValue ?: checkNotNull(BigFraction.ofDouble(exactDoubleOrNaN)).also { fractionValue = it }

    @InternalKlauseApi
    fun negated(): SemanticRational = fraction().negated().semantic()

    @InternalKlauseApi
    fun toDouble(): Double = if (!exactDoubleOrNaN.isNaN()) exactDoubleOrNaN else fraction().toDouble()

    @InternalKlauseApi
    fun projectsExactlyToDouble(): Boolean =
        !exactDoubleOrNaN.isNaN() || fraction().toDoubleExactOrNull() != null

    // Fixed per value; concurrent readers build equal pairs, so the last write wins harmlessly.
    @InternalKlauseApi
    val measured: MeasuredReal
        get() = measuredValue ?: computeMeasured().also { measuredValue = it }

    private fun computeMeasured(): MeasuredReal =
        if (!exactDoubleOrNaN.isNaN()) MeasuredReal.exact(exactDoubleOrNaN) else MeasuredReal.of(fraction())

    private var measuredValue: MeasuredReal? = null

    /** Exact semantic-value construction. */
    companion object {
        /** Additive identity. */
        val ZERO: SemanticRational = SemanticRational(BigFraction.ZERO, 0.0)

        /** Multiplicative identity. */
        val ONE: SemanticRational = SemanticRational(BigFraction.ONE, 1.0)

        /** Capture an exact integer value. */
        fun ofLong(value: Long): SemanticRational = when {
            value == 0L -> ZERO
            value == 1L -> ONE
            value in -MAX_EXACT_INTEGER..MAX_EXACT_INTEGER -> SemanticRational(null, value.toDouble())
            else -> SemanticRational(BigFraction.ofLong(value), Double.NaN)
        }

        /** Capture an exact rational, normalizing sign and common factors. */
        fun of(numerator: BigInt, denominator: BigInt = BIG_ONE): SemanticRational =
            fromFraction(BigFraction.of(numerator, denominator))

        @InternalKlauseApi
        fun fromFraction(value: BigFraction): SemanticRational = when {
            value.isZero -> ZERO
            value == BigFraction.ONE -> ONE
            else -> SemanticRational(value, Double.NaN)
        }

        @InternalKlauseApi
        fun fromDouble(value: Double): SemanticRational {
            require(value.isFinite()) { "semantic rational requires a finite binary64 value: $value" }
            return when {
                value == 0.0 -> ZERO
                value == 1.0 -> ONE
                else -> SemanticRational(null, value)
            }
        }
    }
}

@InternalKlauseApi
fun BigFraction.semantic(): SemanticRational = SemanticRational.fromFraction(this)
