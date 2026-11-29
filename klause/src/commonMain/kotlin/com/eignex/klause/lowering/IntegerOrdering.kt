package com.eignex.klause.lowering

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.global.Increasing
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.LinearOp

internal fun integerOrdering(xs: IntArray, strict: Boolean): Factor = if (xs.size == 2) {
    Linear(intArrayOf(1, -1), xs, LinearOp.LE, if (strict) -1 else 0)
} else {
    Increasing(xs, strict)
}
