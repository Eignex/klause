package com.eignex.util.numbers

/**
 * The nonnegative greatest common divisor of [a] and [b], with zero for two zero operands.
 * The unsigned result can represent the magnitude of [Long.MIN_VALUE].
 */
fun gcdMagnitude(a: Long, b: Long): ULong {
    // Nonpositive magnitudes include Long.MIN_VALUE. Stop at -1 before taking a remainder by it.
    var left = if (a > 0L) -a else a
    var right = if (b > 0L) -b else b
    while (right < -1L) {
        val remainder = left % right
        left = right
        right = remainder
    }
    return if (right == -1L) 1uL else 0uL - left.toULong()
}
