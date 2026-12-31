package com.eignex.klause.ir

import com.eignex.klause.InternalKlauseApi

// Whether `value op bound` holds when `value` compares to `bound` as `order`. `strict` applies to `≤` and `≥`.
@InternalKlauseApi
fun LinearOp.holds(order: Int, strict: Boolean = false): Boolean = when (this) {
    LinearOp.LE -> if (strict) order < 0 else order <= 0
    LinearOp.GE -> if (strict) order > 0 else order >= 0
    LinearOp.EQ -> order == 0
    LinearOp.NE -> order != 0
}

@InternalKlauseApi
fun LinearOp.holds(value: Long, bound: Long): Boolean = when (this) {
    LinearOp.LE -> value <= bound
    LinearOp.GE -> value >= bound
    LinearOp.EQ -> value == bound
    LinearOp.NE -> value != bound
}
