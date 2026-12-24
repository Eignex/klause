package com.eignex.klause.lowering

import com.eignex.klause.ir.PolynomialDistinct
import com.eignex.klause.ir.PolynomialExpression
import com.eignex.klause.ir.PolynomialRealFormula
import com.eignex.klause.ir.PolynomialRelation
import com.eignex.klause.ir.PolynomialSelection
import com.eignex.klause.ir.TranscendentalDistinct
import com.eignex.klause.ir.TranscendentalExpression
import com.eignex.klause.ir.TranscendentalFormula
import com.eignex.klause.ir.children
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.foldGraph
import com.eignex.klause.util.postOrder

internal fun PolynomialRealFormula.functionFormula(cancellation: ExecutionControl): TranscendentalFormula {
    val step = { cancellation.polynomialSourceCheckpoint(1) }
    val expressions = HashMap<PolynomialExpression, TranscendentalExpression>()
    fun expression(root: PolynomialExpression): TranscendentalExpression =
        expressions.postOrder(root, step, { it.children() }) { node, operands ->
            when (node) {
                is PolynomialExpression.Constant -> TranscendentalExpression.Constant(node)
                is PolynomialExpression.Variable -> TranscendentalExpression.Variable(node.id)
                is PolynomialExpression.Sum -> TranscendentalExpression.Sum(operands)
                is PolynomialExpression.Product -> TranscendentalExpression.Product(operands)
                is PolynomialExpression.Power -> TranscendentalExpression.Power(operands.single(), node.exponent)
            }
        }
    return foldGraph(this, step, { it.children() }) { node, operands ->
        when (node) {
            is PolynomialRealFormula.Constant -> TranscendentalFormula.Constant(node.value)
            is PolynomialRealFormula.BooleanVariable -> TranscendentalFormula.BooleanVariable(node.id)
            is PolynomialRealFormula.Atom -> TranscendentalFormula.Atom(expression(node.left), node.relation,
                expression(node.right))
            is PolynomialRealFormula.Not -> TranscendentalFormula.Not(operands.single())
            is PolynomialRealFormula.And -> TranscendentalFormula.And(operands)
            is PolynomialRealFormula.Or -> TranscendentalFormula.Or(operands)
            is PolynomialDistinct -> TranscendentalDistinct(node.operands.map(::expression))
            is PolynomialSelection -> TranscendentalFormula.Atom(TranscendentalExpression.Variable(node.result),
                PolynomialRelation.EQ, TranscendentalExpression.Conditional(operands.single(),
                    expression(node.whenTrue), expression(node.whenFalse)))
        }
    }
}
