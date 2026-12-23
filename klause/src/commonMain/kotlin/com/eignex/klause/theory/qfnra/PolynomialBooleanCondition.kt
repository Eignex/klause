package com.eignex.klause.theory.qfnra

import com.eignex.klause.ir.PolynomialExpression
import com.eignex.klause.ir.PolynomialRealFormula
import com.eignex.klause.ir.PolynomialRelation
import com.eignex.klause.ir.PolynomialSelection
import com.eignex.klause.ir.children
import com.eignex.klause.ir.holds
import com.eignex.klause.lowering.PolynomialRealLowering
import com.eignex.klause.util.foldGraph
import com.eignex.util.numbers.BigFraction

internal object PolynomialBooleanCondition {
    fun apply(
        formula: PolynomialRealFormula,
        bools: Map<Int, Boolean>,
        step: () -> Unit,
        integerPins: Map<Int, Long> = emptyMap(),
    ): PolynomialRealFormula {
        if (bools.isEmpty() && integerPins.isEmpty()) return formula
        val result: PolynomialRealFormula = foldGraph(formula, step, { it.children() }) { node, operands ->
            when (node) {
                is PolynomialRealFormula.BooleanVariable -> bools[node.id.index]
                    ?.let { PolynomialRealFormula.Constant(it) } ?: node
                is PolynomialRealFormula.Atom -> if (integerPins.isEmpty()) node else node.conditionOnPins(integerPins)
                is PolynomialRealFormula.Not -> PolynomialRealLowering.not(operands.single())
                is PolynomialRealFormula.And -> PolynomialRealLowering.and(operands)
                is PolynomialRealFormula.Or -> PolynomialRealLowering.or(operands)
                is PolynomialSelection -> {
                    val condition = operands.single()
                    if (condition is PolynomialRealFormula.Constant) PolynomialRealFormula.Atom(
                        PolynomialExpression.Variable(node.result), PolynomialRelation.EQ,
                        if (condition.value) node.whenTrue else node.whenFalse,
                    ) else PolynomialSelection(node.result, condition, node.whenTrue, node.whenFalse)
                }
                else -> node
            }
        }
        step()
        return result
    }

    private fun PolynomialRealFormula.Atom.conditionOnPins(integerPins: Map<Int, Long>): PolynomialRealFormula {
        val left = left.fixedValue(integerPins) ?: return this
        val right = right.fixedValue(integerPins) ?: return this
        val sign = left.compareTo(right)
        return PolynomialRealFormula.Constant(relation.holds(sign))
    }

    private fun PolynomialExpression.fixedValue(integerPins: Map<Int, Long>): BigFraction? = when (this) {
        is PolynomialExpression.Variable -> integerPins[id.index]?.let(BigFraction::ofLong)
        is PolynomialExpression.Constant -> BigFraction.of(numerator, denominator)
        else -> null
    }
}
