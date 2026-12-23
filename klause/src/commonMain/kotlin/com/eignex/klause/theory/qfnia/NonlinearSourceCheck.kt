package com.eignex.klause.theory.qfnia

import com.eignex.klause.arithmetic.polynomial.AlgebraicArithmetic
import com.eignex.klause.arithmetic.polynomial.PolynomialArithmetic
import com.eignex.klause.ir.PolynomialDistinct
import com.eignex.klause.ir.PolynomialExpression
import com.eignex.klause.ir.PolynomialRealFormula
import com.eignex.klause.ir.PolynomialSelection
import com.eignex.klause.ir.children
import com.eignex.klause.ir.holds
import com.eignex.klause.theory.qfnra.QfNraAssignment
import com.eignex.klause.util.AlgebraicReal
import com.eignex.klause.util.foldGraph
import com.eignex.klause.util.postOrder
import com.eignex.util.numbers.BigFraction

internal fun checkNonlinearSource(
    formula: PolynomialRealFormula,
    assignment: QfNraAssignment,
    arithmetic: PolynomialArithmetic,
): Boolean {
    val algebraic = AlgebraicArithmetic(arithmetic)
    val expressions = HashMap<PolynomialExpression, AlgebraicReal>()
    fun evaluate(root: PolynomialExpression): AlgebraicReal =
        expressions.postOrder(root, { arithmetic.step() }, { it.children() }) { node, operands ->
            when (node) {
                is PolynomialExpression.Constant -> algebraic.rational(BigFraction.of(node.numerator, node.denominator))
                is PolynomialExpression.Variable -> assignment.realValue(node.id.index)
                is PolynomialExpression.Sum ->
                    operands.fold(algebraic.rational(BigFraction.ZERO), algebraic::add)
                is PolynomialExpression.Product ->
                    operands.fold(algebraic.rational(BigFraction.ONE), algebraic::multiply)
                is PolynomialExpression.Power -> algebraic.power(operands.single(), node.exponent)
            }
        }
    val holds = foldGraph(formula, { arithmetic.step() }, { it.children() }) { node, operands ->
        when (node) {
            is PolynomialRealFormula.Constant -> node.value
            is PolynomialRealFormula.BooleanVariable -> assignment.boolValue(node.id.index)
            is PolynomialRealFormula.Not -> !operands.single()
            is PolynomialRealFormula.And -> operands.all { it }
            is PolynomialRealFormula.Or -> operands.any { it }
            is PolynomialDistinct -> {
                val values = node.operands.map(::evaluate)
                var distinct = true
                for (first in values.indices) {
                    for (second in first + 1 until values.size) {
                        arithmetic.step()
                        if (algebraic.compare(values[first], values[second]) == 0) distinct = false
                    }
                }
                distinct
            }
            is PolynomialSelection -> algebraic.compare(assignment.realValue(node.result.index),
                evaluate(if (operands.single()) node.whenTrue else node.whenFalse)) == 0
            is PolynomialRealFormula.Atom ->
                node.relation.holds(algebraic.compare(evaluate(node.left), evaluate(node.right)))
        }
    }
    arithmetic.step()
    return holds
}
