package com.eignex.klause.factor.arithmetic.internals

import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.div
import com.eignex.util.numbers.fitsLong
import com.eignex.util.numbers.times
import com.eignex.util.numbers.toLongExact

internal fun successorOrNull(value: Long): Long? = if (value == Long.MAX_VALUE) null else value + 1

internal fun predecessorOrNull(value: Long): Long? = if (value == Long.MIN_VALUE) null else value - 1

internal fun integralQuotientOrNull(value: Long, divisor: Long): Long? = when {
    divisor == 0L -> null
    value == Long.MIN_VALUE && divisor == -1L -> null
    value % divisor != 0L -> null
    else -> value / divisor
}

internal fun integralQuotientOrNull(value: BigInt, divisor: BigInt): Long? {
    if (divisor == BIG_ZERO) return null
    val quotient = value / divisor
    return if (quotient * divisor == value && quotient.fitsLong()) quotient.toLongExact() else null
}
