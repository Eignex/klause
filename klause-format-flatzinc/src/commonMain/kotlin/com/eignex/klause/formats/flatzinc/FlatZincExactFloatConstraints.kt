package com.eignex.klause.formats.flatzinc

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.lowering.reifyRealLinear
import com.eignex.util.arrays.emptyDoubleArray
import com.eignex.util.arrays.emptyIntArray

internal fun FlatZincCompiler.postExactFloatLinear(
    coefficients: DoubleArray,
    variables: IntArray,
    op: LinearOp,
    bound: Double,
    strict: Boolean = false,
    reifier: Int? = null,
) {
    if (reifier == null && op != LinearOp.NE && variables.isNotEmpty()) {
        factors.add(Linear(emptyIntArray(), emptyDoubleArray(), variables, coefficients, op, bound, strict))
        return
    }
    val atom = reifyRealLinear(coefficients, variables, op, bound, strict)
    postLiteralResult(atom, reifier)
}

internal fun FlatZincCompiler.postFloatBound(variable: Int, op: LinearOp, bound: Double) =
    postExactFloatLinear(doubleArrayOf(1.0), intArrayOf(variable), op, bound)
