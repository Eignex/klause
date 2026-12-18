package com.eignex.klause.lowering

import com.eignex.klause.factor.global.AllDifferent
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.LinearRow
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.PolynomialDistinct
import com.eignex.klause.ir.PolynomialExpression
import com.eignex.klause.ir.PolynomialRealFormula
import com.eignex.klause.ir.PolynomialRelation
import com.eignex.klause.ir.SourceBoolId
import com.eignex.klause.ir.SourceIntId
import com.eignex.klause.ir.SourceRealId
import com.eignex.klause.ir.Term
import com.eignex.klause.theory.EncodingAffineExpression
import com.eignex.klause.theory.EncodingLinearTerm
import com.eignex.klause.theory.LinearEncodingFormula
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction

internal fun allDifferentLinearFormula(
    factor: AllDifferent,
    cancellation: ExecutionControl,
): LinearEncodingFormula? {
    if (factor.isAffine) return affineAllDifferentLinearFormula(factor, cancellation)
    if (cancellation()) return null
    fun comparison(terms: List<Pair<Int, BigFraction>>, op: LinearOp, bound: BigFraction) =
        LinearEncodingFormula.Comparison(
            EncodingAffineExpression(terms.map { (term, coefficient) -> EncodingLinearTerm.source(term, coefficient) }),
            op,
            bound,
        )
    val clauses = ArrayList<LinearEncodingFormula>()
    for (i in factor.vars.indices) {
        for (j in i + 1 until factor.vars.size) {
            cancellation.charge(1L + factor.exceptSet.size)
            if (cancellation()) return null
            val a = Term.ofIntVar(factor.vars[i])
            val b = Term.ofIntVar(factor.vars[j])
            val choices = arrayListOf<LinearEncodingFormula>(
                comparison(listOf(a to BigFraction.ONE, b to BigFraction.ONE.negated()), LinearOp.NE, BigFraction.ZERO),
            )
            for (position in intArrayOf(i, j)) {
                if (factor.presents.isNotEmpty()) choices += comparison(
                    listOf(Term.ofLit(factor.presents[position]) to BigFraction.ONE), LinearOp.EQ, BigFraction.ZERO,
                )
            }
            for (value in factor.exceptSet) {
                choices += comparison(listOf(a to BigFraction.ONE), LinearOp.EQ, BigFraction.ofLong(value))
            }
            clauses += LinearEncodingFormula.Or(choices)
        }
    }
    return LinearEncodingFormula.And(clauses)
}

private fun affineAllDifferentLinearFormula(
    factor: AllDifferent,
    cancellation: ExecutionControl,
): LinearEncodingFormula? {
    if (cancellation()) return null
    val operands = factor.operands
    val differences = ArrayList<LinearEncodingFormula>()
    val collisions = ArrayList<LinearEncodingFormula>()
    for (first in operands.indices) {
        for (second in first + 1 until operands.size) {
            val left = operands[first]
            val right = operands[second]
            cancellation.charge(1L + left.size + right.size)
            if (cancellation()) return null
            val terms = left.references.zip(left.coefficients) { ref, coeff -> EncodingLinearTerm.source(ref, coeff) } +
                right.references.zip(right.coefficients) { ref, coeff ->
                    EncodingLinearTerm.source(ref, coeff.negated())
                }
            val expression = EncodingAffineExpression(terms, left.constant - right.constant)
            differences += LinearEncodingFormula.Comparison(expression, LinearOp.NE, BigFraction.ZERO)
            if (factor.activator != LinearRow.ALWAYS) {
                collisions += LinearEncodingFormula.Comparison(expression, LinearOp.EQ, BigFraction.ZERO)
            }
        }
    }
    val distinct = LinearEncodingFormula.And(differences)
    if (factor.activator == LinearRow.ALWAYS) return distinct
    val activator = EncodingAffineExpression(
        listOf(EncodingLinearTerm.source(Term.ofLit(Lit.make(factor.activator, true)), BigFraction.ONE)),
    )
    val activatorOff = LinearEncodingFormula.Comparison(activator, LinearOp.EQ, BigFraction.ZERO)
    val activatorOn = LinearEncodingFormula.Comparison(activator, LinearOp.EQ, BigFraction.ONE)
    return LinearEncodingFormula.And(
        listOf(
            LinearEncodingFormula.Or(listOf(activatorOff, distinct)),
            LinearEncodingFormula.Or(listOf(activatorOn, LinearEncodingFormula.Or(collisions))),
        ),
    )
}

internal fun allDifferentPolynomialFormula(
    factor: AllDifferent,
    integer: (SourceIntId) -> PolynomialExpression,
    real: (SourceRealId) -> PolynomialExpression,
    conditional: (PolynomialRealFormula, PolynomialExpression, PolynomialExpression) -> PolynomialExpression,
    cancellation: ExecutionControl,
): PolynomialRealFormula? {
    if (factor.isAffine) return affineAllDifferentPolynomialFormula(factor, integer, real, conditional, cancellation)
    if (cancellation()) return null
    val clauses = ArrayList<PolynomialRealFormula>()
    for (i in factor.vars.indices) {
        for (j in i + 1 until factor.vars.size) {
            cancellation.charge(1L + factor.exceptSet.size)
            if (cancellation()) return null
            val a = integer(SourceIntId(factor.vars[i]))
            val b = integer(SourceIntId(factor.vars[j]))
            val choices = arrayListOf<PolynomialRealFormula>(PolynomialRealFormula.Atom(a, PolynomialRelation.NE, b))
            for (position in intArrayOf(i, j)) {
                if (factor.presents.isEmpty()) continue
                val literal = factor.presents[position]
                val boolean = PolynomialRealFormula.BooleanVariable(SourceBoolId(Lit.variable(literal)))
                choices += if (Lit.isPositive(literal)) PolynomialRealFormula.Not(boolean) else boolean
            }
            for (value in factor.exceptSet) {
                choices += PolynomialRealFormula.Atom(
                    a, PolynomialRelation.EQ, PolynomialRealLowering.constant(BigFraction.ofLong(value)),
                )
            }
            clauses += PolynomialRealFormula.Or(choices)
        }
    }
    return PolynomialRealFormula.And(clauses)
}

private fun affineAllDifferentPolynomialFormula(
    factor: AllDifferent,
    integer: (SourceIntId) -> PolynomialExpression,
    real: (SourceRealId) -> PolynomialExpression,
    conditional: (PolynomialRealFormula, PolynomialExpression, PolynomialExpression) -> PolynomialExpression,
    cancellation: ExecutionControl,
): PolynomialRealFormula? {
    if (cancellation()) return null
    val values = ArrayList<PolynomialExpression>()
    for (operand in factor.operands) {
        val terms = arrayListOf<PolynomialExpression>(PolynomialRealLowering.constant(operand.constant))
        for ((reference, coefficient) in operand.references.zip(operand.coefficients)) {
            cancellation.charge(1)
            if (cancellation()) return null
            val coordinate = when {
                Term.isInt(reference) -> integer(SourceIntId(Term.intVar(reference)))
                Term.isReal(reference) -> real(SourceRealId(Term.realVar(reference)))
                else -> conditional(
                    PolynomialRealFormula.BooleanVariable(SourceBoolId(Lit.variable(Term.lit(reference)))),
                    PolynomialRealLowering.constant(BigFraction.ONE),
                    PolynomialRealLowering.constant(BigFraction.ZERO),
                )
            }
            terms += PolynomialExpression.Product(listOf(PolynomialRealLowering.constant(coefficient), coordinate))
        }
        values += PolynomialExpression.Sum(terms)
    }
    if (cancellation()) return null
    val formula = PolynomialDistinct(values)
    return if (factor.activator == LinearRow.ALWAYS) formula else PolynomialRealLowering.equivalent(
        PolynomialRealFormula.BooleanVariable(SourceBoolId(factor.activator)), formula,
    )
}
