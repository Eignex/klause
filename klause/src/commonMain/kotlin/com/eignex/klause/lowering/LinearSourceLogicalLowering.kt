package com.eignex.klause.lowering

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.global.AllDifferent
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.LinearSourceExtension
import com.eignex.klause.ir.LinearSourcePredicate
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.PolynomialRelation
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction

internal fun LinearSourceExtension.Logical.auxiliaryBooleans(): Int = nodes.sumOf { node ->
    when (node) {
        is LinearSourcePredicate.Not -> 0
        is LinearSourcePredicate.Comparison -> if (node.relation.isEquality()) 3 else 1
        else -> 1
    }
}

internal fun LinearSourceExtension.Logical.lower(
    columns: IntArray,
    factors: MutableList<Factor>,
    nextBoolean: () -> Int,
    stop: ExecutionControl,
): Boolean {
    val cnf = object : CnfLowering {
        override val factors = factors
        override fun newBool() = nextBoolean()
        override var trueLitCache = -1
    }
    val literals = IntArray(nodes.size)
    for ((index, node) in nodes.withIndex()) {
        stop.charge(1L)
        if (stop()) return false
        literals[index] = when (node) {
            is LinearSourcePredicate.Fixed -> Lit.make(nextBoolean(), true).also {
                factors += Clause(intArrayOf(if (node.value) it else Lit.negate(it)))
            }
            is LinearSourcePredicate.Not -> Lit.negate(literals[node.operand])
            is LinearSourcePredicate.Junction -> {
                stop.charge(node.operands.size.toLong())
                if (stop()) return false
                val operands = node.operands.map { literals[it] }
                if (node.conjunction) cnf.tseitinAnd(operands) else cnf.tseitinOr(operands)
            }
            is LinearSourcePredicate.Comparison -> {
                val affine = node.difference
                stop.charge(affine.terms.size.toLong())
                if (stop()) return false
                val references = affine.terms.map { columns[it.column] }.toIntArray()
                val coefficients = affine.terms.map {
                    BigFraction.of(it.coefficient.numerator, it.coefficient.denominator)
                }
                fun reify(op: LinearOp, strict: Boolean): Int {
                    val boolean = nextBoolean()
                    val lit = Lit.make(boolean, true)
                    factors += Linear.exact(
                        references, coefficients, op, affine.constant.negated(), strict,
                        Linear.Reification.EQUIVALENT, lit,
                    )
                    return lit
                }
                when (node.relation) {
                    PolynomialRelation.LT -> reify(LinearOp.LE, strict = true)
                    PolynomialRelation.LE -> reify(LinearOp.LE, strict = false)
                    PolynomialRelation.GT -> reify(LinearOp.GE, strict = true)
                    PolynomialRelation.GE -> reify(LinearOp.GE, strict = false)
                    PolynomialRelation.EQ, PolynomialRelation.NE -> {
                        // The real LP never has to enforce a disequality in a single row.
                        val unequal = cnf.tseitinOr(listOf(reify(LinearOp.LE, true), reify(LinearOp.GE, true)))
                        if (node.relation == PolynomialRelation.EQ) Lit.negate(unequal) else unequal
                    }
                }
            }
            is LinearSourcePredicate.Distinct -> {
                val operands = node.operands.map { operand ->
                    stop.charge(operand.terms.size.toLong() + 1L)
                    if (stop()) return false
                    AllDifferent.Operand(operand.terms.map { columns[it.column] }.toIntArray(),
                        operand.terms.map { BigFraction.of(it.coefficient.numerator, it.coefficient.denominator) },
                        operand.constant)
                }
                val boolean = nextBoolean()
                factors += AllDifferent(operands, boolean)
                Lit.make(boolean, true)
            }
        }
    }
    factors += Clause(intArrayOf(literals[root]))
    return true
}

private fun PolynomialRelation.isEquality() = this == PolynomialRelation.EQ || this == PolynomialRelation.NE
