package com.eignex.klause.formats

import com.eignex.klause.util.powerBySquaring
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_TEN
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.isZero
import com.eignex.util.numbers.magnitudeBitLength
import com.eignex.util.numbers.parseBigInt
import com.eignex.util.numbers.signum
import com.eignex.util.numbers.times
import com.eignex.util.numbers.unaryMinus

// Largest decimal exponent whose power of ten fits within BigInt's 32-bit bit-length representation:
// floor(646_456_992 * log2(10)) + 1 = 2_147_483_645 <= Int.MAX_VALUE.
internal const val MAX_REPRESENTABLE_DECIMAL_SCALE = 646_456_992

internal data class ParsedDecimal(val significand: BigInt, val scale: Int) {
    val isZero: Boolean get() = significand.isZero()
    val sign: Int get() = significand.signum()

    fun negated(): ParsedDecimal = if (isZero) this else ParsedDecimal(-significand, scale)

    fun toBigFraction(checkpoint: (Long) -> Unit = {}): BigFraction = decimalFraction(significand, scale, checkpoint)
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
        significand == -BIG_ONE) 0L else significand.magnitudeBitLength().toLong()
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
