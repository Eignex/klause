package com.eignex.klause.factor

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.model.IntCmpOp

/**
 * Builds `aux ↔ (intVar ⟨op⟩ bound)` as a reified [Linear]. Strict comparisons shift the bound by 1,
 * since [LinearOp] has no strict forms.
 */
fun reifiedIntCompare(auxBoolVar: Int, intVar: Int, op: IntCmpOp, bound: Int): Linear {
    val (linOp, adjustedBound) = when (op) {
        IntCmpOp.LE -> LinearOp.LE to bound

        IntCmpOp.LT -> LinearOp.LE to checkedBound(bound.toLong() - 1, op, bound)

        IntCmpOp.GE -> LinearOp.GE to bound

        IntCmpOp.GT -> LinearOp.GE to checkedBound(bound.toLong() + 1, op, bound)

        IntCmpOp.EQ -> LinearOp.EQ to bound

        IntCmpOp.NE -> LinearOp.NE to bound
    }
    return Linear.reified(Lit.make(auxBoolVar, true), intArrayOf(1), intArrayOf(intVar), linOp, adjustedBound)
}

// ±1 shift of a strict-inequality bound can wrap past Int range (e.g. x > Int.MAX_VALUE).
private fun checkedBound(value: Long, op: IntCmpOp, bound: Int): Int {
    require(value in Int.MIN_VALUE.toLong()..Int.MAX_VALUE.toLong()) {
        "reifiedIntCompare: $op bound $bound adjusts to $value which exceeds Int range"
    }
    return value.toInt()
}
