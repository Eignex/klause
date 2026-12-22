package com.eignex.klause.formats

import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_TEN
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.parseBigInt
import com.eignex.util.numbers.times
import kotlin.math.abs

// Source literal readers admit exact scales within the same representational limit.
internal const val MAX_EXACT_DECIMAL_SCALE = 100_000

// Removing trailing zeros avoids expanding exact integral decimals.
internal fun unsignedDecimalFraction(token: String): BigFraction? {
    if (!UNSIGNED_DECIMAL.matches(token)) return null
    val exponentAt = token.indexOfFirst { it == 'e' || it == 'E' }
    val mantissa = if (exponentAt < 0) token else token.substring(0, exponentAt)
    val exponent = if (exponentAt < 0) 0L else token.substring(exponentAt + 1).toLongOrNull() ?: return null
    val dot = mantissa.indexOf('.')
    val places = if (dot < 0) 0 else mantissa.length - dot - 1
    val digits = mantissa.replace(".", "").trimStart('0')
    if (digits.isEmpty()) return BigFraction.ZERO
    val significand = digits.trimEnd('0')
    if (exponent < Long.MIN_VALUE + places || exponent > Long.MAX_VALUE - digits.length) return null
    val scale = exponent - places + (digits.length - significand.length)
    if (scale !in -MAX_EXACT_DECIMAL_SCALE.toLong()..MAX_EXACT_DECIMAL_SCALE.toLong()) return null
    return decimalFraction(parseBigInt(significand), scale.toInt())
}

internal fun decimalFraction(significand: BigInt, scale: Int): BigFraction = when {
    scale == 0 -> BigFraction.of(significand, BIG_ONE)
    scale < 0 -> BigFraction.of(significand, decimalPower(abs(scale)))
    else -> BigFraction.of(significand * decimalPower(scale), BIG_ONE)
}

private val UNSIGNED_DECIMAL = Regex("(?:[0-9]+(?:\\.[0-9]*)?|\\.[0-9]+)(?:[eE][+-]?[0-9]+)?")

private val smallDecimalPowers: Array<BigInt> = Array(19) { index -> bigIntOf(decimalLongPower(index)) }

private fun decimalLongPower(exponent: Int): Long {
    var power = 1L
    repeat(exponent) { power *= 10L }
    return power
}

internal fun decimalPower(exponent: Int): BigInt {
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
