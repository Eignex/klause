package com.eignex.klause.theory.qfnra

import com.eignex.klause.ir.PolynomialExpression
import com.eignex.klause.ir.PolynomialRealFormula
import com.eignex.klause.ir.PolynomialRelation
import com.eignex.klause.ir.PolynomialSelection
import com.eignex.klause.lowering.PolynomialRealLowering
import com.eignex.util.numbers.BigFraction

internal object PolynomialBooleanCondition {
    fun apply(
        formula: PolynomialRealFormula,
        bools: Map<Int, Boolean>,
        step: () -> Unit,
        integerPins: Map<Int, Long> = emptyMap(),
    ): PolynomialRealFormula {
        if (bools.isEmpty() && integerPins.isEmpty()) return formula
        val values = HashMap<PolynomialRealFormula, PolynomialRealFormula>()
        val work = ArrayDeque<Pair<PolynomialRealFormula, Boolean>>()
        work.addLast(formula to false)
        while (work.isNotEmpty()) {
            step()
            val (node, combine) = work.removeLast()
            if (node in values) continue
            val children = when (node) {
                is PolynomialRealFormula.And -> node.operands
                is PolynomialRealFormula.Or -> node.operands
                is PolynomialRealFormula.Not -> listOf(node.operand)
                is PolynomialSelection -> listOf(node.condition)
                else -> emptyList()
            }
            if (!combine && children.isNotEmpty()) {
                work.addLast(node to true)
                for (child in children.asReversed()) work.addLast(child to false)
                continue
            }
            values[node] = when (node) {
                is PolynomialRealFormula.BooleanVariable -> bools[node.id.index]
                    ?.let { PolynomialRealFormula.Constant(it) } ?: node
                is PolynomialRealFormula.Atom -> if (integerPins.isEmpty()) node else node.conditionOnPins(integerPins)
                is PolynomialRealFormula.Not -> PolynomialRealLowering.not(values.getValue(node.operand))
                is PolynomialRealFormula.And -> PolynomialRealLowering.and(children.map(values::getValue))
                is PolynomialRealFormula.Or -> PolynomialRealLowering.or(children.map(values::getValue))
                is PolynomialSelection -> {
                    val condition = values.getValue(node.condition)
                    if (condition is PolynomialRealFormula.Constant) PolynomialRealFormula.Atom(
                        PolynomialExpression.Variable(node.result), PolynomialRelation.EQ,
                        if (condition.value) node.whenTrue else node.whenFalse,
                    ) else PolynomialSelection(node.result, condition, node.whenTrue, node.whenFalse)
                }
                else -> node
            }
        }
        step()
        return values.getValue(formula)
    }

    private fun PolynomialRealFormula.Atom.conditionOnPins(integerPins: Map<Int, Long>): PolynomialRealFormula {
        val left = left.fixedValue(integerPins) ?: return this
        val right = right.fixedValue(integerPins) ?: return this
        val sign = left.compareTo(right)
        return PolynomialRealFormula.Constant(when (relation) {
            PolynomialRelation.EQ -> sign == 0
            PolynomialRelation.NE -> sign != 0
            PolynomialRelation.LT -> sign < 0
            PolynomialRelation.LE -> sign <= 0
            PolynomialRelation.GT -> sign > 0
            PolynomialRelation.GE -> sign >= 0
        })
    }

    private fun PolynomialExpression.fixedValue(integerPins: Map<Int, Long>): BigFraction? = when (this) {
        is PolynomialExpression.Variable -> integerPins[id.index]?.let(BigFraction::ofLong)
        is PolynomialExpression.Constant -> BigFraction.of(numerator, denominator)
        else -> null
    }
}
