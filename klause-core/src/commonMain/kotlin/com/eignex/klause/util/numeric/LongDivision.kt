package com.eignex.klause.util.numeric

import com.eignex.klause.InternalKlauseApi

// The quotient of a and nonzero b rounded toward positive infinity, wrapping only for Long.MIN_VALUE / -1.
@InternalKlauseApi
fun ceilDivLong(a: Long, b: Long): Long {
    val q = a / b
    return if (a % b != 0L && (a xor b) >= 0L) q + 1L else q
}

// Null for a zero divisor or a quotient past the word range.
@InternalKlauseApi
fun floorDivOrNull(a: Long, b: Long): Long? = if (escapesWord(a, b)) null else a.floorDiv(b)

@InternalKlauseApi
fun ceilDivOrNull(a: Long, b: Long): Long? = if (escapesWord(a, b)) null else ceilDivLong(a, b)

private fun escapesWord(a: Long, b: Long): Boolean = b == 0L || (a == Long.MIN_VALUE && b == -1L)
