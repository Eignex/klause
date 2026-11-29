package com.eignex.klause.lowering

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.LinearOp

internal inline fun singleValueCountSum(
    xs: IntArray,
    value: Long,
    count: Int?,
    bound: Long = 0,
    indicator: (Int, Long) -> Int,
): Linear {
    val channels = IntArray(xs.size) { indicator(xs[it], value) }
    val coefficients = LongArray(xs.size + if (count == null) 0 else 1) { if (it < xs.size) 1L else -1L }
    return Linear(coefficients, if (count == null) channels else channels + count, LinearOp.EQ, bound)
}
