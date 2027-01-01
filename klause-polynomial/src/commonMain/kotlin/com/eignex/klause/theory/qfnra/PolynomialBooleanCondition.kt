package com.eignex.klause.theory.qfnra

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.ir.PolynomialExpression
import com.eignex.klause.ir.PolynomialRealFormula
import com.eignex.klause.ir.PolynomialRelation
import com.eignex.klause.ir.PolynomialSelection
import com.eignex.klause.lowering.PolynomialRealLowering
import com.eignex.util.graph.foldGraph

@InternalKlauseApi
object PolynomialBooleanCondition {
    fun apply(
        formula: PolynomialRealFormula,
        bools: Map<Int, Boolean>,
        step: () -> Unit,
    ): PolynomialRealFormula {
        if (bools.isEmpty()) return formula
        val result: PolynomialRealFormula = foldGraph(formula, step, { it.children() }) { node, operands ->
            when (node) {
                is PolynomialRealFormula.BooleanVariable -> bools[node.id.index]
                    ?.let { PolynomialRealFormula.Constant(it) } ?: node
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
}
