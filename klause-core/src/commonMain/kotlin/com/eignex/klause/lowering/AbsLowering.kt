package com.eignex.klause.lowering

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.factor.arithmetic.Abs
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.WideAffineInt
import com.eignex.klause.ir.LinearForm
import com.eignex.klause.ir.LinearOp
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.unaryMinus

@InternalKlauseApi
fun absoluteValueRows(factor: Abs): List<LinearForm> = when {
    factor.isAffine -> {
        val op = checkNotNull(factor.affineOperand)
        val res = checkNotNull(factor.affineResult)
        listOf(
            LinearForm.Conjunction(listOf(res.comparedTo(WideAffineInt(emptyMap(), BIG_ZERO), BIG_ONE, LinearOp.GE))),
            LinearForm.Disjunction(
                listOf(res.comparedTo(op, BIG_ONE, LinearOp.EQ), res.comparedTo(op, -BIG_ONE, LinearOp.EQ)),
            ),
        )
    }
    factor.isReal -> listOf(
        LinearForm.Conjunction(listOf(realRow(intArrayOf(factor.result), doubleArrayOf(1.0), LinearOp.GE))),
        LinearForm.Disjunction(
            listOf(
                realRow(intArrayOf(factor.result, factor.operand), doubleArrayOf(1.0, -1.0), LinearOp.EQ),
                realRow(intArrayOf(factor.result, factor.operand), doubleArrayOf(1.0, 1.0), LinearOp.EQ),
            ),
        ),
    )
    else -> absoluteValueRows(factor.operand, factor.result)
}

@InternalKlauseApi
fun absoluteValueRows(operand: Int, result: Int): List<LinearForm> = listOf(
    LinearForm.Conjunction(listOf(Linear(intArrayOf(1), intArrayOf(result), LinearOp.GE, 0))),
    LinearForm.Disjunction(
        listOf(
            Linear(intArrayOf(1, -1), intArrayOf(result, operand), LinearOp.EQ, 0),
            Linear(intArrayOf(1, 1), intArrayOf(result, operand), LinearOp.EQ, 0),
        ),
    ),
)

private fun realRow(vars: IntArray, coeffs: DoubleArray, op: LinearOp): Linear =
    Linear(intArrayOf(), doubleArrayOf(), vars, coeffs, op, 0.0)
