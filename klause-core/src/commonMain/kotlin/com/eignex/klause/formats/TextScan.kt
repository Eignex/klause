package com.eignex.klause.formats

import com.eignex.klause.InternalKlauseApi

// A character scan rather than a `\s` regex is deterministic across Kotlin targets and compiles no pattern.
@InternalKlauseApi
fun String.splitWhitespace(): List<String> {
    val out = ArrayList<String>()
    val n = length
    var i = 0
    while (i < n) {
        while (i < n && this[i].isWhitespace()) i++
        if (i >= n) break
        val start = i
        while (i < n && !this[i].isWhitespace()) i++
        out.add(substring(start, i))
    }
    return out
}

// The signed 64-bit integer that [from, to) starts with, digits running up to [stoppedAt]. [invalid] answers a missing
// digit or a value out of range. Accumulates negatively, which reaches both ends of the range.
@InternalKlauseApi
inline fun scanLong(
    from: Int,
    to: Int,
    charAt: (Int) -> Char,
    stoppedAt: (Int) -> Unit,
    invalid: () -> Nothing,
): Long {
    var p = from
    val negative = p < to && charAt(p) == '-'
    if (negative || (p < to && charAt(p) == '+')) p++
    val firstDigit = p
    var value = 0L
    while (p < to) {
        val digit = charAt(p) - '0'
        if (digit !in 0..9) break
        if (value < Long.MIN_VALUE / 10) invalid()
        value *= 10
        if (value < Long.MIN_VALUE + digit) invalid()
        value -= digit
        p++
    }
    if (p == firstDigit || (!negative && value == Long.MIN_VALUE)) invalid()
    stoppedAt(p)
    return if (negative) value else -value
}
