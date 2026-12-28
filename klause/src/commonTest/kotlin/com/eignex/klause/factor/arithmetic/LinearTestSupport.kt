package com.eignex.klause.factor.arithmetic

import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.util.numbers.BigFraction

// The one-term row `ref op rhs`, tied to Boolean 0 unless `guard` names another literal.
internal fun guardedRow(
    ref: Int,
    op: LinearOp,
    rhs: BigFraction,
    strict: Boolean = false,
    reification: Linear.Reification = Linear.Reification.EQUIVALENT,
    guard: Int = Lit.make(0, true),
) = Linear.exact(intArrayOf(ref), listOf(BigFraction.ONE), op, rhs, strict, reification, guard)
