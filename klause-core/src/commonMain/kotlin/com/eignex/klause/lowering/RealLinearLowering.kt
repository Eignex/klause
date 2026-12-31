package com.eignex.klause.lowering

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Term
import com.eignex.util.arrays.emptyDoubleArray
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.numbers.BigFraction

@InternalKlauseApi
fun CnfLowering.reifyRealLinear(
    coefficients: DoubleArray,
    variables: IntArray,
    op: LinearOp,
    bound: Double,
    strict: Boolean = false,
): Int {
    // Adding zero turns -0.0 into 0.0, which compareTo tells apart.
    if (variables.isEmpty()) return constantLit(op.holds(0.0.compareTo(bound + 0.0), strict))
    return reifyRealRelation(op, strict) { lit, side, strictSide ->
        Linear.reified(lit, emptyIntArray(), emptyDoubleArray(), variables, coefficients, side, bound, strictSide)
    }
}

@InternalKlauseApi
fun CnfLowering.reifyExactRealLinear(
    coefficients: List<BigFraction>,
    variables: IntArray,
    op: LinearOp,
    bound: BigFraction,
    strict: Boolean = false,
): Int {
    if (variables.isEmpty() || coefficients.all { it.isZero }) {
        return constantLit(op.holds(BigFraction.ZERO.compareTo(bound), strict))
    }
    return reifyRealRelation(op, strict) { lit, side, strictSide ->
        val refs = IntArray(variables.size) { Term.ofRealVar(variables[it]) }
        Linear.exact(
            refs, coefficients, side, bound, strictSide,
            reification = Linear.Reification.EQUIVALENT, activatorLit = lit,
        )
    }
}

private fun CnfLowering.reifyRealRelation(
    op: LinearOp,
    strict: Boolean,
    row: (lit: Int, side: LinearOp, strict: Boolean) -> Linear,
): Int {
    fun reify(side: LinearOp, strictSide: Boolean): Int {
        val lit = Lit.make(newBool(), true)
        factors.add(row(lit, side, strictSide))
        return lit
    }
    if (op == LinearOp.LE || op == LinearOp.GE) return reify(op, strict)
    val equal = tseitinAnd(listOf(reify(LinearOp.LE, false), reify(LinearOp.GE, false)))
    return if (op == LinearOp.EQ) equal else Lit.negate(equal)
}
