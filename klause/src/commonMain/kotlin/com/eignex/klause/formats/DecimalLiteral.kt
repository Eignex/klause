package com.eignex.klause.formats

import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.powerBySquaring
import com.eignex.klause.util.stoppedAfter
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_TEN
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.isZero
import com.eignex.util.numbers.magnitudeBitLength
import com.eignex.util.numbers.parseBigInt
import com.eignex.util.numbers.signum
import com.eignex.util.numbers.times
import com.eignex.util.numbers.toLongExact
import com.eignex.util.numbers.unaryMinus

// Largest decimal exponent whose power of ten fits within BigInt's 32-bit bit-length representation:
// floor(646_456_992 * log2(10)) + 1 = 2_147_483_645 <= Int.MAX_VALUE.
internal const val MAX_REPRESENTABLE_DECIMAL_SCALE = 646_456_992

internal class SourceNumberInterrupted : RuntimeException("source decimal materialization interrupted")

internal fun ExecutionControl.sourceNumberCheckpoint(): (Long) -> Unit = { units ->
    if (stoppedAfter(units)) throw SourceNumberInterrupted()
}

internal data class ParsedDecimal(val significand: BigInt, val scale: Int) {
    val isZero: Boolean get() = significand.isZero()
    val sign: Int get() = significand.signum()
    val isInteger: Boolean get() = isZero || scale >= 0

    fun negated(): ParsedDecimal = if (isZero) this else ParsedDecimal(-significand, scale)

    fun toBigFraction(checkpoint: (Long) -> Unit = {}): BigFraction = decimalFraction(significand, scale, checkpoint)

    fun smallIntOrNull(): Long? {
        if (isZero) return 0L
        if (scale !in 0..18) return null
        val scaled = if (scale == 0) significand else significand * smallDecimalPowers[scale]
        return if (scaled >= BIG_LONG_MIN && scaled <= BIG_LONG_MAX) scaled.toLongExact() else null
    }

    // Exact comparison against any single-digit signed integer (-9..9) without expanding 10^scale.
    fun compareToSmallInt(target: Long): Int {
        require(target in -9L..9L) { "small integer comparison requires target in -9..9: $target" }
        if (isZero) return 0L.compareTo(target)
        val signCmp = sign.compareTo(target.compareTo(0L))
        if (signCmp != 0) return signCmp
        if (scale == 0) return significand.compareTo(bigIntOf(target))
        val positive = sign > 0
        val magnitude = if (positive) significand else -significand
        val targetMag = if (target < 0L) -target else target
        val magCmp = if (scale > 0) {
            1 // normalized magnitude >= 1 and 10^scale >= 10 > 9
        } else {
            val digits = magnitude.toString()
            val intDigits = digits.length + scale
            when {
                intDigits <= 0 -> -1 // 0 < |value| < 1 <= targetMag
                intDigits > 1 -> 1 // |value| >= 10 > targetMag
                else -> {
                    val leading = (digits[0] - '0').toLong()
                    // scale < 0 with trailing zeros trimmed implies a strictly positive fractional part.
                    if (leading >= targetMag) 1 else -1
                }
            }
        }
        return if (positive) magCmp else -magCmp
    }
}

internal sealed interface SourceNumber {
    val isZero: Boolean
    val sign: Int
    val isInteger: Boolean

    fun negated(): SourceNumber
    fun toFraction(checkpoint: (Long) -> Unit = {}): BigFraction
    fun smallIntOrNull(): Long? = null
    fun compareToSmallInt(target: Long): Int = toFraction().compareTo(BigFraction.ofLong(target))

    operator fun plus(other: SourceNumber): SourceNumber = when {
        this.isZero -> other
        other.isZero -> this
        else -> Combined(this, other, subtract = false)
    }

    operator fun minus(other: SourceNumber): SourceNumber = when {
        other.isZero -> this
        this.isZero -> other.negated()
        else -> Combined(this, other, subtract = true)
    }

    data class Exact(val value: BigFraction) : SourceNumber {
        override val isZero: Boolean get() = value.isZero
        override val sign: Int get() = value.signum()
        override val isInteger: Boolean get() = value.isInteger
        override fun negated(): SourceNumber = if (isZero) this else Exact(value.negated())
        override fun toFraction(checkpoint: (Long) -> Unit): BigFraction = value
        override fun smallIntOrNull(): Long? = value.toLongExactOrNull()
    }

    data class Decimal(val value: ParsedDecimal) : SourceNumber {
        override val isZero: Boolean get() = value.isZero
        override val sign: Int get() = value.sign
        override val isInteger: Boolean get() = value.isInteger
        override fun negated(): SourceNumber = if (isZero) this else Decimal(value.negated())
        override fun toFraction(checkpoint: (Long) -> Unit): BigFraction = value.toBigFraction(checkpoint)
        override fun smallIntOrNull(): Long? = value.smallIntOrNull()
        override fun compareToSmallInt(target: Long): Int = value.compareToSmallInt(target)
    }

    data class Halved(val inner: SourceNumber) : SourceNumber {
        override val isZero: Boolean get() = inner.isZero
        override val sign: Int get() = inner.sign
        override val isInteger: Boolean get() = toFraction().isInteger
        override fun negated(): SourceNumber = if (isZero) this else Halved(inner.negated())
        override fun toFraction(checkpoint: (Long) -> Unit): BigFraction {
            val value = inner.toFraction(checkpoint)
            if (value.isZero) return BigFraction.ZERO
            checkpoint(maxOf(1L, value.maxBitLength().toLong() / Long.SIZE_BITS))
            return value * HALF_FRACTION
        }
    }

    class Combined(
        val left: SourceNumber,
        val right: SourceNumber,
        val subtract: Boolean,
        val negateAll: Boolean = false,
    ) : SourceNumber {
        override val isZero: Boolean get() = false
        override val sign: Int get() = toFraction().signum()
        override val isInteger: Boolean get() = toFraction().isInteger
        override fun negated(): SourceNumber = Combined(left, right, subtract, !negateAll)

        override fun toFraction(checkpoint: (Long) -> Unit): BigFraction {
            val stack = ArrayDeque<Pair<SourceNumber, Boolean>>()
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
                        val value = node.toFraction(checkpoint)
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
    }

    companion object {
        val ZERO: SourceNumber = Exact(BigFraction.ZERO)
        val ONE: SourceNumber = Exact(BigFraction.ONE)
        val MINUS_ONE: SourceNumber = Exact(BigFraction.MINUS_ONE)

        fun of(value: BigFraction): SourceNumber = Exact(value)
        fun of(value: ParsedDecimal): SourceNumber = if (value.isZero) ZERO else Decimal(value)
    }
}

private val HALF_FRACTION = BigFraction.ofLong(2L).reciprocal()
private val BIG_LONG_MIN = bigIntOf(Long.MIN_VALUE)
private val BIG_LONG_MAX = bigIntOf(Long.MAX_VALUE)

// Exact comparison of two nonnegative integer SourceNumbers without expanding 10^scale.
internal fun compareNonNegativeDecimalIntegers(left: SourceNumber, right: SourceNumber): Int {
    if (left.isZero && right.isZero) return 0
    if (left.isZero) return -1
    if (right.isZero) return 1
    val leftParts = left.nonNegativeDecimalIntegerParts()
    val rightParts = right.nonNegativeDecimalIntegerParts()
    if (leftParts != null && rightParts != null) {
        val (aDigits, aScale) = leftParts
        val (bDigits, bScale) = rightParts
        val aLen = aDigits.length.toLong() + aScale
        val bLen = bDigits.length.toLong() + bScale
        if (aLen != bLen) return aLen.compareTo(bLen)
        val overlap = maxOf(aDigits.length, bDigits.length)
        for (i in 0 until overlap) {
            val ac = if (i < aDigits.length) aDigits[i] else '0'
            val bc = if (i < bDigits.length) bDigits[i] else '0'
            if (ac != bc) return ac.compareTo(bc)
        }
        return 0
    }
    return left.toFraction().compareTo(right.toFraction())
}

private fun SourceNumber.nonNegativeDecimalIntegerParts(): Pair<String, Int>? = when (this) {
    is SourceNumber.Decimal ->
        if (value.scale >= 0 && value.sign > 0) value.significand.toString() to value.scale else null
    is SourceNumber.Exact ->
        if (value.isInteger && value.signum() > 0) value.num.toString() to 0 else null
    else -> null
}

// Removing trailing zeros avoids expanding exact integral decimals and keeps syntax parsing O(token.length).
internal fun isUnsignedDecimalLiteral(token: String): Boolean {
    if (!UNSIGNED_DECIMAL.matches(token)) return false
    val exponentAt = token.indexOfFirst { it == 'e' || it == 'E' }
    return exponentAt < 0 || token.substring(exponentAt + 1).toLongOrNull() != null
}

internal fun parseUnsignedDecimal(token: String): ParsedDecimal? {
    if (!UNSIGNED_DECIMAL.matches(token)) return null
    val exponentAt = token.indexOfFirst { it == 'e' || it == 'E' }
    val mantissa = if (exponentAt < 0) token else token.substring(0, exponentAt)
    val exponent = if (exponentAt < 0) 0L else token.substring(exponentAt + 1).toLongOrNull() ?: return null
    val dot = mantissa.indexOf('.')
    val places = if (dot < 0) 0 else mantissa.length - dot - 1
    val digits = mantissa.replace(".", "").trimStart('0')
    if (digits.isEmpty()) return ParsedDecimal(BIG_ZERO, 0)
    val significand = digits.trimEnd('0')
    if (exponent < Long.MIN_VALUE + places || exponent > Long.MAX_VALUE - digits.length) return null
    val scale = exponent - places + (digits.length - significand.length)
    if (scale !in -MAX_REPRESENTABLE_DECIMAL_SCALE.toLong()..MAX_REPRESENTABLE_DECIMAL_SCALE.toLong()) return null
    val intScale = scale.toInt()
    val significandValue = parseBigInt(significand)
    if (intScale > 0 && !fitsRepresentableDecimalProduct(significandValue, intScale)) return null
    return ParsedDecimal(significandValue, intScale)
}

// Removing trailing zeros avoids expanding exact integral decimals.
internal fun unsignedDecimalFraction(token: String, checkpoint: (Long) -> Unit = {}): BigFraction? =
    parseUnsignedDecimal(token)?.toBigFraction(checkpoint)

internal fun decimalFraction(
    significand: BigInt,
    scale: Int,
    checkpoint: (Long) -> Unit = {},
): BigFraction = when {
    scale == 0 -> BigFraction.of(significand, BIG_ONE)
    scale < 0 -> BigFraction.of(significand, decimalPower(-scale, checkpoint))
    else -> {
        val power = decimalPower(scale, checkpoint)
        val value = when (significand) {
            BIG_ONE -> power
            -BIG_ONE -> -power
            else -> {
                val bits = significand.magnitudeBitLength().toLong() + power.magnitudeBitLength().toLong()
                checkpoint(maxOf(1L, bits / Long.SIZE_BITS))
                significand * power
            }
        }
        BigFraction.of(value, BIG_ONE)
    }
}

private val UNSIGNED_DECIMAL = Regex("(?:[0-9]+(?:\\.[0-9]*)?|\\.[0-9]+)(?:[eE][+-]?[0-9]+)?")

private val smallDecimalPowers: Array<BigInt> = Array(19) { index -> bigIntOf(decimalLongPower(index)) }

private fun decimalLongPower(exponent: Int): Long {
    var power = 1L
    repeat(exponent) { power *= 10L }
    return power
}

// Upper bound on bits(10^exponent): ceil(exponent * log2(10)) + 1, exact in Long up to MAX_REPRESENTABLE_DECIMAL_SCALE.
private fun decimalPowerMaxBits(exponent: Int): Long =
    (exponent.toLong() * 3_321_928_095L + 999_999_999L) / 1_000_000_000L + 1L

internal fun fitsRepresentableDecimalProduct(significand: BigInt, scale: Int): Boolean {
    if (scale <= 0 || significand.isZero()) return true
    val powerBits = decimalPowerMaxBits(scale)
    val extraBits = if (significand == BIG_ONE ||
        significand == -BIG_ONE
    ) {
        0L
    } else {
        significand.magnitudeBitLength().toLong()
    }
    return extraBits + powerBits <= Int.MAX_VALUE.toLong()
}

internal fun decimalPower(exponent: Int, checkpoint: (Long) -> Unit = {}): BigInt {
    require(exponent >= 0) { "decimal power exponent must be nonnegative: $exponent" }
    if (exponent < smallDecimalPowers.size) return smallDecimalPowers[exponent]
    require(exponent <= MAX_REPRESENTABLE_DECIMAL_SCALE) {
        "decimal scale $exponent exceeds representable BigInt width"
    }
    return powerBySquaring(BIG_TEN, BIG_ONE, exponent, step = { checkpoint(1L) }) { left, right ->
        val bits = left.magnitudeBitLength().toLong() + right.magnitudeBitLength().toLong()
        checkpoint(maxOf(1L, bits / Long.SIZE_BITS))
        left * right
    }
}
