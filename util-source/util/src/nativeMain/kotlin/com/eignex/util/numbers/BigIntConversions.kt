@file:Suppress("UndocumentedPublicFunction")

package com.eignex.util.numbers

import kotlin.math.floor

private const val DECIMAL_DIGITS = 9
private const val DECIMAL_BASE = 1_000_000_000uL

actual fun parseBigInt(text: String): BigInt {
    requireDecimalInteger(text)
    text.toLongOrNull()?.let { return bigIntOf(it) }
    val sign = if (text[0] == '-') -1 else 1
    var start = if (text[0] == '-' || text[0] == '+') 1 else 0
    // A group of nine digits fits in one word. Accumulate in place, most significant group first.
    val words = IntArray((text.length - start - 1) / DECIMAL_DIGITS + 1)
    var end = start + (text.length - start - 1) % DECIMAL_DIGITS + 1
    var size = 0
    while (start < text.length) {
        var carry = 0uL
        while (start < end) carry = carry * 10uL + (text[start++] - '0').toULong()
        for (i in 0 until size) {
            carry += words[i].unsigned() * DECIMAL_BASE
            words[i] = carry.toInt()
            carry = carry shr WORD_BITS
        }
        if (carry != 0uL) words[size++] = carry.toInt()
        end += DECIMAL_DIGITS
    }
    return signed(sign, words)
}

internal fun BigInt.decimalString(): String {
    val scratch = IntArray(size) { word(it).toInt() }
    var used = scratch.size
    val digits = StringBuilder()
    while (used > 0) {
        var remainder = 0uL
        for (i in used - 1 downTo 0) {
            val value = (remainder shl WORD_BITS) or scratch[i].unsigned()
            scratch[i] = (value / DECIMAL_BASE).toInt()
            remainder = value % DECIMAL_BASE
        }
        if (scratch[used - 1] == 0) used--
        var group = remainder.toInt()
        do {
            digits.append('0' + group % 10)
            group /= 10
        } while (group != 0 || (used > 0 && digits.length % DECIMAL_DIGITS != 0))
    }
    if (sign < 0) digits.append('-')
    return digits.reverse().toString()
}

private const val DOUBLE_SIGNIFICAND_BITS = 52
private const val DOUBLE_EXPONENT_MASK = 0x7ffL
private const val DOUBLE_EXPONENT_BIAS = 1023
private const val DOUBLE_SIGNIFICAND_MASK = (1L shl DOUBLE_SIGNIFICAND_BITS) - 1
private const val LONG_RANGE_LIMIT = 9.223372036854775808E18

actual fun floorBigInt(value: Double): BigInt {
    require(value.isFinite()) { "Cannot floor a non-finite value: $value" }
    val floored = floor(value)
    if (floored >= -LONG_RANGE_LIMIT && floored < LONG_RANGE_LIMIT) return bigIntOf(floored.toLong())
    // All finite values outside the Long range are integral. Decode them without decimal rounding.
    val bits = floored.toRawBits()
    val exponent = ((bits shr DOUBLE_SIGNIFICAND_BITS) and DOUBLE_EXPONENT_MASK).toInt() - DOUBLE_EXPONENT_BIAS
    val significand = (bits and DOUBLE_SIGNIFICAND_MASK) or (1L shl DOUBLE_SIGNIFICAND_BITS)
    return bigIntOf(if (floored < 0) -significand else significand) shl (exponent - DOUBLE_SIGNIFICAND_BITS)
}

actual fun BigInt.toDouble(): Double {
    if (fitsLong()) return toLong().toDouble()
    val exponent = magnitudeBitLength() - 1
    if (exponent > DOUBLE_EXPONENT_BIAS) return if (sign < 0) Double.NEGATIVE_INFINITY else Double.POSITIVE_INFINITY
    // Retain one guard bit. At a midpoint the low retained bit decides which even neighbor wins.
    val shift = exponent - DOUBLE_SIGNIFICAND_BITS - 1
    val top = (this shr shift).low.toLong()
    var fraction = (top shr 1) and DOUBLE_SIGNIFICAND_MASK
    if (top and 1L != 0L && (top and 2L != 0L || hasLowBits(shift))) fraction++
    // Addition carries a rounded-up significand into the exponent, including overflow to infinity.
    val bits = ((exponent + DOUBLE_EXPONENT_BIAS).toLong() shl DOUBLE_SIGNIFICAND_BITS) + fraction
    return Double.fromBits(if (sign < 0) bits or Long.MIN_VALUE else bits)
}

private fun BigInt.hasLowBits(count: Int): Boolean {
    val whole = count / WORD_BITS
    for (i in 0 until whole) if (word(i) != 0uL) return true
    return word(whole) and ((1uL shl (count % WORD_BITS)) - 1uL) != 0uL
}
