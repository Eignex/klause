package com.eignex.klause.formats.mps

import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_TEN
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.signum
import com.eignex.util.numbers.times
import com.eignex.util.numbers.unaryMinus
import kotlin.math.abs

// The editable projection retains its raw bits independently of the source value, even when a sum overflows.
internal sealed class MpsSourceNumber(val double: Double) {
    abstract val fraction: BigFraction
    abstract val sign: Int
    open val literalBound: Boolean get() = false

    fun plus(other: MpsSourceNumber): MpsSourceNumber =
        Rational(fraction + other.fraction, double + other.double)

    // Round the sum of binary64 inputs once, even when an intermediate sum exceeds binary64.
    fun addBinaryCoefficient(other: MpsSourceNumber): MpsSourceNumber {
        if (this is Ieee && other is Ieee) return IeeePair(double, other.double)
        val sum = fraction + other.fraction
        val projection = if (double == 0.0 && other.double == 0.0) double + other.double else sum.toDouble()
        return Rational(sum, projection)
    }

    fun minus(other: MpsSourceNumber): MpsSourceNumber =
        Rational(fraction - other.fraction, double - other.double)

    open fun negated(): MpsSourceNumber = Rational(fraction.negated(), -double)

    fun absolute(): MpsSourceNumber = if (sign < 0) negated() else this

    private class Decimal(private val significand: Long, private val scale: Int, projection: Double) :
        MpsSourceNumber(projection) {
        override val fraction: BigFraction get() = if (scale == 0) {
            when (significand) {
                1L -> BigFraction.ONE
                -1L -> BigFraction.MINUS_ONE
                else -> BigFraction.ofLong(significand)
            }
        } else decimalFraction(bigIntOf(significand), scale)
        override val sign: Int get() = significand.compareTo(0L)

        override fun negated(): MpsSourceNumber = if (significand == Long.MIN_VALUE) {
            WideDecimal(-bigIntOf(significand), scale, -double)
        } else decimal(-significand, scale, -double)
    }

    private class WideDecimal(private val significand: BigInt, private val scale: Int, projection: Double) :
        MpsSourceNumber(projection) {
        override val fraction: BigFraction get() = decimalFraction(significand, scale)
        override val sign: Int get() = significand.signum()

        override fun negated(): MpsSourceNumber = WideDecimal(-significand, scale, -double)
    }

    private class Rational(
        override val fraction: BigFraction,
        projection: Double,
        override val literalBound: Boolean = false,
    ) : MpsSourceNumber(projection) {
        override val sign: Int get() = fraction.signum()
    }

    private class Ieee(value: Double, override val literalBound: Boolean) : MpsSourceNumber(value) {
        override val fraction: BigFraction get() = checkNotNull(BigFraction.ofDouble(double))
        override val sign: Int get() = when {
            double < 0.0 -> -1
            double > 0.0 -> 1
            else -> 0
        }
    }

    // A binary64 addition rounds two inputs correctly. Keep the operands until the row is complete
    // in case further duplicates require recovering their sum without that rounding.
    private class IeeePair(private val left: Double, private val right: Double) : MpsSourceNumber(left + right) {
        override val fraction: BigFraction
            get() = checkNotNull(BigFraction.ofDouble(left)) + checkNotNull(BigFraction.ofDouble(right))
        override val sign: Int get() = fraction.signum()
    }

    companion object {
        val ZERO: MpsSourceNumber = Decimal(0L, 0, 0.0)
        val ONE: MpsSourceNumber = Decimal(1L, 0, 1.0)

        fun decimal(significand: Long, scale: Int, projection: Double): MpsSourceNumber = when {
            significand == 0L && projection.toRawBits() == 0L -> ZERO
            significand == 1L && scale == 0 -> ONE
            else -> Decimal(significand, scale, projection)
        }

        fun decimal(significand: BigInt, scale: Int, projection: Double): MpsSourceNumber =
            WideDecimal(significand, scale, projection)

        fun bound(value: BigFraction): MpsSourceNumber = Rational(value, value.toDouble(), literalBound = true)

        fun ieee(value: Double): MpsSourceNumber = ieee(value, false)

        fun ieee(value: Double, literalBound: Boolean): MpsSourceNumber {
            require(value.isFinite()) { "MPS source number must be finite" }
            return Ieee(value, literalBound)
        }

        fun binaryProjection(value: Double): MpsSourceNumber = Ieee(value, literalBound = false)
    }
}

// A parsed bound or row side whose magnitude reaches [infiniteBound] is absent; a caller-supplied literal is kept.
internal fun MpsSourceNumber?.finiteMps(infiniteBound: BigFraction): BigFraction? = this?.let { number ->
    number.fraction.takeIf {
        number.literalBound || if (it.signum() < 0) it > infiniteBound.negated() else it < infiniteBound
    }
}

private fun decimalFraction(significand: BigInt, scale: Int): BigFraction = when {
    scale == 0 -> BigFraction.of(significand, BIG_ONE)
    scale < 0 -> BigFraction.of(significand, decimalPower(abs(scale)))
    else -> BigFraction.of(significand * decimalPower(scale), BIG_ONE)
}

private val smallDecimalPowers: Array<BigInt> = Array(19) { index -> bigIntOf(decimalLongPower(index)) }

private fun decimalLongPower(exponent: Int): Long {
    var power = 1L
    repeat(exponent) { power *= 10L }
    return power
}

private fun decimalPower(exponent: Int): BigInt {
    if (exponent < smallDecimalPowers.size) return smallDecimalPowers[exponent]
    var remaining = exponent
    var factor = BIG_TEN
    var result = BIG_ONE
    while (remaining > 0) {
        if (remaining and 1 == 1) result *= factor
        remaining = remaining ushr 1
        if (remaining > 0) factor *= factor
    }
    return result
}
