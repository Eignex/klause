package com.eignex.klause.lowering

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Term
import com.eignex.util.arrays.emptyDoubleArray
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.numbers.BigFraction

internal fun CnfLowering.reifyRealLinear(
    coefficients: DoubleArray,
    variables: IntArray,
    op: LinearOp,
    bound: Double,
    strict: Boolean = false,
): Int {
    if (variables.isEmpty()) {
        val holds = when (op) {
            LinearOp.LE -> if (strict) 0.0 < bound else 0.0 <= bound
            LinearOp.GE -> if (strict) 0.0 > bound else 0.0 >= bound
            LinearOp.EQ -> 0.0 == bound
            LinearOp.NE -> 0.0 != bound
        }
        return if (holds) trueLit() else Lit.negate(trueLit())
    }
    return when (op) {
        LinearOp.EQ -> tseitinAnd(
            listOf(
                reifyRealLinear(coefficients, variables, LinearOp.LE, bound),
                reifyRealLinear(coefficients, variables, LinearOp.GE, bound),
            ),
        )

        LinearOp.NE -> Lit.negate(reifyRealLinear(coefficients, variables, LinearOp.EQ, bound))

        LinearOp.LE, LinearOp.GE -> {
            val aux = newBool()
            val auxLit = Lit.make(aux, true)
            factors.add(
                Linear.reified(auxLit, emptyIntArray(), emptyDoubleArray(), variables, coefficients, op, bound, strict),
            )
            auxLit
        }
    }
}

internal fun CnfLowering.reifyExactRealLinear(
    coefficients: List<BigFraction>,
    variables: IntArray,
    op: LinearOp,
    bound: BigFraction,
    strict: Boolean = false,
): Int {
    if (variables.isEmpty() || coefficients.all { it.isZero }) {
        val holds = when (op) {
            LinearOp.LE -> if (strict) BigFraction.ZERO < bound else BigFraction.ZERO <= bound
            LinearOp.GE -> if (strict) BigFraction.ZERO > bound else BigFraction.ZERO >= bound
            LinearOp.EQ -> BigFraction.ZERO == bound
            LinearOp.NE -> BigFraction.ZERO != bound
        }
        return if (holds) trueLit() else Lit.negate(trueLit())
    }
    return when (op) {
        LinearOp.EQ -> tseitinAnd(
            listOf(
                reifyExactRealLinear(coefficients, variables, LinearOp.LE, bound),
                reifyExactRealLinear(coefficients, variables, LinearOp.GE, bound),
            ),
        )

        LinearOp.NE -> Lit.negate(reifyExactRealLinear(coefficients, variables, LinearOp.EQ, bound))

        LinearOp.LE, LinearOp.GE -> {
            val aux = newBool()
            val auxLit = Lit.make(aux, true)
            val refs = IntArray(variables.size) { Term.ofRealVar(variables[it]) }
            factors.add(
                Linear.exact(
                    refs, coefficients, op, bound, strict,
                    reification = Linear.Reification.EQUIVALENT, activatorLit = auxLit,
                ),
            )
            auxLit
        }
    }
}
