package com.eignex.util.numbers

/** `a + b`, or `null` on 64-bit overflow. */
fun addExactOrNull(a: Long, b: Long): Long? = checkedAdd(a, b) { return null }

/** `a - b`, or `null` on 64-bit overflow. */
fun subExactOrNull(a: Long, b: Long): Long? = checkedSub(a, b) { return null }

/** `a * b`, or `null` on 64-bit overflow. */
fun mulExactOrNull(a: Long, b: Long): Long? = checkedMul(a, b) { return null }

// Allow arithmetic loops to handle overflow without boxing successful Long results.
internal inline fun checkedAdd(a: Long, b: Long, overflow: () -> Nothing): Long {
    val result = a + b
    return if ((a xor result) and (b xor result) < 0L) overflow() else result
}

internal inline fun checkedSub(a: Long, b: Long, overflow: () -> Nothing): Long {
    val result = a - b
    return if ((a xor b) and (a xor result) < 0L) overflow() else result
}

internal inline fun checkedMul(a: Long, b: Long, overflow: () -> Nothing): Long {
    if (a == 0L || b == 0L) return 0L
    val result = a * b
    return if (result / a != b || (a == -1L && b == Long.MIN_VALUE)) overflow() else result
}
