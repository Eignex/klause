package com.eignex.klause.compile

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.Power
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.SourceRealId
import com.eignex.klause.model.ContinuousRealEquality
import com.eignex.klause.model.ContinuousRealExpr
import com.eignex.klause.util.IdentityKey

internal fun Lowering.assertContinuousEquality(equality: ContinuousRealEquality) {
    fun lift(expression: ContinuousRealExpr, target: Int? = null): Int = continuousColumns.getOrPut(
        IdentityKey(expression),
    ) {
        when (expression) {
            is ContinuousRealExpr.Affine -> {
                val terms = expression.coefficients.filterValues { it != 0.0 }
                val ids = terms.keys.map { name ->
                    realVarIdByName.getValue(name)
                }
                if (terms.size == 1 && terms.values.single() == 1.0 && expression.constant == 0.0) {
                    ids.single()
                } else if (terms.isEmpty()) {
                    newRealVar(expression.constant, expression.constant)
                } else {
                    val result = newRealVar(
                        Double.NEGATIVE_INFINITY, Double.POSITIVE_INFINITY,
                    )
                    factors += Linear(
                        intArrayOf(), doubleArrayOf(), (ids + result).toIntArray(),
                        (terms.values + -1.0).toDoubleArray(), LinearOp.EQ, -expression.constant,
                    )
                    result
                }
            }
            is ContinuousRealExpr.Power -> {
                val base = lift(expression.base)
                val result = target ?: newRealVar(Double.NEGATIVE_INFINITY, Double.POSITIVE_INFINITY)
                factors += Power(Power.Coordinate.Real(SourceRealId(base)), expression.exponent,
                    Power.Coordinate.Real(SourceRealId(result)))
                result
            }
            is ContinuousRealExpr.Multiply -> {
                val a = lift(expression.left)
                val b = lift(expression.right)
                val result = target ?: newRealVar(Double.NEGATIVE_INFINITY, Double.POSITIVE_INFINITY)
                continuousProduct(a, b, result)
                result
            }
        }
    }
    fun equate(expression: ContinuousRealExpr, result: Int) {
        val left = lift(expression, result)
        if (left != result) {
            factors += Linear(intArrayOf(), doubleArrayOf(),
                intArrayOf(left, result), doubleArrayOf(1.0, -1.0), LinearOp.EQ, 0.0)
        }
    }
    if (equality.left is ContinuousRealExpr.Affine && equality.right !is ContinuousRealExpr.Affine) {
        equate(equality.right, lift(equality.left))
    } else {
        equate(equality.left, lift(equality.right))
    }
}
