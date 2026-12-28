package com.eignex.klause.formats

import com.eignex.klause.util.EXACT_DECIMAL_POWERS_OF_TEN
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.MAX_EXACT_DECIMAL_DIGITS
import com.eignex.klause.util.MAX_EXACT_INTEGER_DOUBLE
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
    fun exactBinary64OrNull(): Double? = null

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
        override fun exactBinary64OrNull(): Double? = when {
            value === BigFraction.ZERO -> 0.0
            value === BigFraction.ONE -> 1.0
            value === BigFraction.MINUS_ONE -> -1.0
            else -> null
        }
    }

    data class Binary64(val value: Double) : SourceNumber {
        init {
            require(value.isFinite()) { "binary64 source number must be finite: $value" }
        }

        override val isZero: Boolean get() = value == 0.0
        override val sign: Int get() = when {
            value < 0.0 -> -1
            value > 0.0 -> 1
            else -> 0
        }
        override val isInteger: Boolean get() = toFraction().isInteger
        override fun negated(): SourceNumber = if (isZero) this else Binary64(-value)
        override fun toFraction(checkpoint: (Long) -> Unit): BigFraction = checkNotNull(BigFraction.ofDouble(value))
        override fun smallIntOrNull(): Long? {
            if (value == 0.0) return 0L
            if (value >= -MAX_EXACT_INTEGER_DOUBLE && value <= MAX_EXACT_INTEGER_DOUBLE) {
                val truncated = value.toLong()
                return if (truncated.toDouble() == value) truncated else null
            }
            return toFraction().toLongExactOrNull()
        }
        override fun compareToSmallInt(target: Long): Int = value.compareTo(target.toDouble())
        override fun exactBinary64OrNull(): Double = value
    }

    // An exact model keeps one of these for every coefficient, so only a significand outside `Long` takes a `BigInt`.
    data class Decimal(private val narrow: Long, private val wide: BigInt?, private val scale: Int) : SourceNumber {
        val value: ParsedDecimal get() = ParsedDecimal(wide ?: bigIntOf(narrow), scale)
        override val isZero: Boolean get() = sign == 0
        override val sign: Int get() = wide?.signum() ?: narrow.compareTo(0L)
        override val isInteger: Boolean get() = value.isInteger
        override fun negated(): SourceNumber = of(value.negated())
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
        fun of(value: ParsedDecimal): SourceNumber = when {
            value.isZero -> ZERO
            value.significand.magnitudeBitLength() < Long.SIZE_BITS ->
                Decimal(value.significand.toLongExact(), wide = null, value.scale)
            else -> Decimal(narrow = 0L, value.significand, value.scale)
        }

        fun ofDouble(value: Double): SourceNumber {
            require(value.isFinite()) { "binary64 source number must be finite: $value" }
            return when {
                value == 0.0 -> ZERO
                value == 1.0 -> ONE
                value == -1.0 -> MINUS_ONE
                else -> Binary64(value)
            }
        }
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
internal fun isUnsignedDecimalLiteral(token: String): Boolean =
    isUnsignedDecimalLiteral(token, 0, token.length)

internal fun isUnsignedDecimalLiteral(
    text: CharSequence,
    start: Int,
    end: Int,
    allowDExponent: Boolean = false,
): Boolean {
    if (start >= end) return false
    var i = start
    while (i < end && text[i] in '0'..'9') i++
    val intDigits = i - start
    var fracDigits = 0
    if (i < end && text[i] == '.') {
        i++
        val fracStart = i
        while (i < end && text[i] in '0'..'9') i++
        fracDigits = i - fracStart
    }
    if (intDigits == 0 && fracDigits == 0) return false
    if (i == end) return true
    val expMarker = text[i]
    val validExpMarker = expMarker == 'e' || expMarker == 'E' ||
        (allowDExponent && (expMarker == 'd' || expMarker == 'D'))
    if (!validExpMarker) return false
    return parseAsciiLongOrNull(text, i + 1, end) != null
}

// Scans the longest prefix at `start` matching `(?:[0-9]+(?:\.[0-9]*)?|\.[0-9]+)(?:[eE][+-]?[0-9]+)?`, or -1.
internal fun scanUnsignedDecimalEnd(text: CharSequence, start: Int): Int {
    val n = text.length
    if (start >= n) return -1
    var i = start
    while (i < n && text[i] in '0'..'9') i++
    val intDigits = i - start
    var fracDigits = 0
    if (i < n && text[i] == '.') {
        i++
        val fracStart = i
        while (i < n && text[i] in '0'..'9') i++
        fracDigits = i - fracStart
    }
    if (intDigits == 0 && fracDigits == 0) return -1
    val mantissaEnd = i
    if (i < n && (text[i] == 'e' || text[i] == 'E')) {
        i++
        if (i < n && (text[i] == '+' || text[i] == '-')) i++
        val expDigitsStart = i
        while (i < n && text[i] in '0'..'9') i++
        if (i > expDigitsStart) return i
    }
    return mantissaEnd
}

// Parses a signed decimal literal into its exact nearest binary64 value, or NaN if invalid (or non-finite when
// `!allowInfinite`). Uses IEEE-754 single-rounding multiplication/division when both significand and power of ten
// are exact in binary64, falling back to `String.toDoubleOrNull` for wider inputs.
@Suppress("CyclomaticComplexMethod", "LongMethod", "NestedBlockDepth", "ReturnCount")
internal fun parseSignedDecimalDouble(
    text: CharSequence,
    start: Int,
    end: Int,
    allowDExponent: Boolean = false,
    allowInfinite: Boolean = false,
): Double {
    if (start >= end) return Double.NaN
    var i = start
    var negative = false
    when (text[i]) {
        '-' -> {
            negative = true
            i++
        }
        '+' -> i++
    }
    if (i >= end) return Double.NaN
    var sig = 0L
    var sigDigits = 0
    var trailingZeros = 0
    var fracDigits = 0
    var anyDigit = false
    var seenDot = false
    var fastExact = true
    while (i < end) {
        val c = text[i]
        if (c in '0'..'9') {
            anyDigit = true
            if (seenDot) fracDigits++
            if (c == '0') {
                if (sigDigits > 0) trailingZeros++
            } else {
                if (trailingZeros > 0) {
                    if (fastExact && sigDigits + trailingZeros + 1 <= MAX_EXACT_DECIMAL_DIGITS) {
                        repeat(trailingZeros) { sig *= 10L }
                        sigDigits += trailingZeros
                    } else {
                        fastExact = false
                    }
                    trailingZeros = 0
                }
                if (fastExact && sigDigits < MAX_EXACT_DECIMAL_DIGITS) {
                    sig = sig * 10L + (c - '0')
                    sigDigits++
                } else {
                    fastExact = false
                }
            }
            i++
        } else if (c == '.' && !seenDot) {
            seenDot = true
            i++
        } else {
            break
        }
    }
    if (!anyDigit) return Double.NaN
    var exp = 0L
    var hasD = false
    if (i < end) {
        val c = text[i]
        when {
            c == 'e' || c == 'E' -> i++
            allowDExponent && (c == 'd' || c == 'D') -> {
                hasD = true
                i++
            }
            else -> return Double.NaN
        }
        exp = parseAsciiLongOrNull(text, i, end) ?: return Double.NaN
    }
    if (sig == 0L) return if (negative) -0.0 else 0.0
    if (fastExact && exp in -1_000_000L..1_000_000L) {
        val scale = exp - fracDigits.toLong() + trailingZeros.toLong()
        val maxPow = EXACT_DECIMAL_POWERS_OF_TEN.size - 1
        if (scale in -maxPow.toLong()..maxPow.toLong()) {
            val mag = when {
                scale == 0L -> sig.toDouble()
                scale > 0L -> sig.toDouble() * EXACT_DECIMAL_POWERS_OF_TEN[scale.toInt()]
                else -> sig.toDouble() / EXACT_DECIMAL_POWERS_OF_TEN[(-scale).toInt()]
            }
            return if (negative) -mag else mag
        }
    }
    val raw = text.substring(start, end)
    val normalized = if (hasD) raw.replace('D', 'E').replace('d', 'E') else raw
    val parsed = normalized.toDoubleOrNull() ?: return Double.NaN
    return if (parsed.isFinite() || (allowInfinite && !parsed.isNaN())) parsed else Double.NaN
}

private fun parseAsciiLongOrNull(text: CharSequence, start: Int, end: Int): Long? {
    if (start >= end) return null
    var i = start
    var negative = false
    when (text[i]) {
        '-' -> {
            negative = true
            i++
        }
        '+' -> i++
    }
    if (i >= end) return null
    val limit = if (negative) Long.MIN_VALUE else -Long.MAX_VALUE
    val multmin = limit / 10L
    var acc = 0L
    while (i < end) {
        val c = text[i]
        if (c !in '0'..'9') return null
        val digit = c - '0'
        if (acc < multmin) return null
        acc *= 10L
        if (acc < limit + digit) return null
        acc -= digit
        i++
    }
    return if (negative) acc else -acc
}

internal fun parseUnsignedDecimal(token: String): ParsedDecimal? {
    val n = token.length
    if (n == 0) return null
    var i = 0
    while (i < n && token[i] in '0'..'9') i++
    val intDigits = i
    var dot = -1
    var fracDigits = 0
    if (i < n && token[i] == '.') {
        dot = i
        i++
        val fracStart = i
        while (i < n && token[i] in '0'..'9') i++
        fracDigits = i - fracStart
    }
    if (intDigits == 0 && fracDigits == 0) return null
    val mantissaEnd = i
    val exponent = if (i == n) {
        0L
    } else {
        val c = token[i]
        if (c != 'e' && c != 'E') return null
        parseAsciiLongOrNull(token, i + 1, n) ?: return null
    }
    val mantissa = if (mantissaEnd == n) token else token.substring(0, mantissaEnd)
    val places = if (dot < 0) 0 else fracDigits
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
