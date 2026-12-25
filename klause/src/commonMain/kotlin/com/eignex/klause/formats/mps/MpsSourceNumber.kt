package com.eignex.klause.formats.mps

import com.eignex.klause.formats.ParsedDecimal
import com.eignex.klause.formats.SourceNumber
import com.eignex.klause.formats.decimalFraction
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.signum
import com.eignex.util.numbers.unaryMinus

// The editable projection retains its raw bits independently of the source value, even when a sum overflows.
internal sealed class MpsSourceNumber(val double: Double) {
    abstract val fraction: BigFraction
    abstract val sign: Int
    open val literalBound: Boolean get() = false

    open fun fraction(checkpoint: (Long) -> Unit): BigFraction = fraction

    open fun smallIntOrNull(): Long? = null

    open fun toSourceNumber(): SourceNumber = SourceNumber.of(fraction)

    fun plus(other: MpsSourceNumber): MpsSourceNumber =
        Combined(this, other, subtract = false, projection = double + other.double)

    // Round the sum of binary64 inputs once, even when an intermediate sum exceeds binary64.
    fun addBinaryCoefficient(other: MpsSourceNumber): MpsSourceNumber {
        if (this is Ieee && other is Ieee) return IeeePair(double, other.double)
        val sum = fraction + other.fraction
        val projection = if (double == 0.0 && other.double == 0.0) double + other.double else sum.toDouble()
        return Rational(sum, projection)
    }

    fun minus(other: MpsSourceNumber): MpsSourceNumber =
        Combined(this, other, subtract = true, projection = double - other.double)

    open fun negated(): MpsSourceNumber = Rational(fraction.negated(), -double)

    fun absolute(): MpsSourceNumber = if (sign < 0) negated() else this

    private class Decimal(private val significand: Long, private val scale: Int, projection: Double) :
        MpsSourceNumber(projection) {
        override val fraction: BigFraction get() = fraction {}

        override fun fraction(checkpoint: (Long) -> Unit): BigFraction = if (scale == 0) {
            when (significand) {
                1L -> BigFraction.ONE
                -1L -> BigFraction.MINUS_ONE
                else -> BigFraction.ofLong(significand)
            }
        } else decimalFraction(bigIntOf(significand), scale, checkpoint)

        override val sign: Int get() = significand.compareTo(0L)

        override fun smallIntOrNull(): Long? = ParsedDecimal(bigIntOf(significand), scale).smallIntOrNull()

        override fun toSourceNumber(): SourceNumber = SourceNumber.of(ParsedDecimal(bigIntOf(significand), scale))

        override fun negated(): MpsSourceNumber = if (significand == Long.MIN_VALUE) {
            WideDecimal(-bigIntOf(significand), scale, -double)
        } else decimal(-significand, scale, -double)
    }

    private class WideDecimal(private val significand: BigInt, private val scale: Int, projection: Double) :
        MpsSourceNumber(projection) {
        override val fraction: BigFraction get() = fraction {}
        override fun fraction(checkpoint: (Long) -> Unit): BigFraction = decimalFraction(significand, scale, checkpoint)
        override val sign: Int get() = significand.signum()

        override fun smallIntOrNull(): Long? = ParsedDecimal(significand, scale).smallIntOrNull()

        override fun toSourceNumber(): SourceNumber = SourceNumber.of(ParsedDecimal(significand, scale))

        override fun negated(): MpsSourceNumber = WideDecimal(-significand, scale, -double)
    }

    private class Combined(
        private val left: MpsSourceNumber,
        private val right: MpsSourceNumber,
        private val subtract: Boolean,
        projection: Double,
        private val negateAll: Boolean = false,
    ) : MpsSourceNumber(projection) {
        override val fraction: BigFraction get() = fraction {}

        override fun fraction(checkpoint: (Long) -> Unit): BigFraction {
            val stack = ArrayDeque<Pair<MpsSourceNumber, Boolean>>()
            stack.addLast(this to false)
            var total = BigFraction.ZERO
            while (stack.isNotEmpty()) {
                val (node, neg) = stack.removeLast()
                when (node) {
                    is Combined -> {
                        val effectiveNeg = neg xor node.negateAll
                        stack.addLast(node.right to (effectiveNeg xor node.subtract))
                        stack.addLast(node.left to effectiveNeg)
                    }
                    else -> {
                        val value = node.fraction(checkpoint)
                        val term = if (neg) value.negated() else value
                        if (total.isZero) {
                            total = term
                        } else if (!term.isZero) {
                            val bits = total.maxBitLength().toLong() + term.maxBitLength().toLong()
                            checkpoint(maxOf(1L, bits / Long.SIZE_BITS))
                            total += term
                        }
                    }
                }
            }
            return total
        }

        override val sign: Int get() = fraction.signum()

        override fun toSourceNumber(): SourceNumber {
            val combined = if (subtract) {
                left.toSourceNumber() - right.toSourceNumber()
            } else {
                left.toSourceNumber() + right.toSourceNumber()
            }
            return if (negateAll) combined.negated() else combined
        }

        override fun negated(): MpsSourceNumber = Combined(left, right, subtract, -double, !negateAll)
    }

    private class Rational(
        override val fraction: BigFraction,
        projection: Double,
        override val literalBound: Boolean = false,
    ) : MpsSourceNumber(projection) {
        override val sign: Int get() = fraction.signum()
        override fun smallIntOrNull(): Long? = fraction.toLongExactOrNull()
    }

    private class Ieee(value: Double, override val literalBound: Boolean) : MpsSourceNumber(value) {
        override val fraction: BigFraction get() = checkNotNull(BigFraction.ofDouble(double))
        override val sign: Int get() = when {
            double < 0.0 -> -1
            double > 0.0 -> 1
            else -> 0
        }
        override fun smallIntOrNull(): Long? = fraction.toLongExactOrNull()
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

// A parsed bound or row side whose magnitude reaches `infiniteBound` is absent; a caller-supplied literal is kept.
internal fun MpsSourceNumber?.finiteMps(
    infiniteBound: BigFraction,
    checkpoint: (Long) -> Unit = {},
): BigFraction? = this?.let { number ->
    number.fraction(checkpoint).takeIf {
        number.literalBound || if (it.signum() < 0) it > infiniteBound.negated() else it < infiniteBound
    }
}
