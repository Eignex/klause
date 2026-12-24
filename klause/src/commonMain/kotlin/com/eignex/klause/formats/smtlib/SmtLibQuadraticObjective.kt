package com.eignex.klause.formats.smtlib

import com.eignex.klause.ir.PolynomialExpression
import com.eignex.klause.ir.PolynomialRealFormula
import com.eignex.klause.ir.QuadraticObjectiveSpec
import com.eignex.klause.ir.QuadraticVariable
import com.eignex.klause.ir.SourceBoolId
import com.eignex.klause.ir.SourceIntId
import com.eignex.klause.ir.SourceRealId
import com.eignex.klause.ir.children
import com.eignex.klause.lowering.PolynomialConditional
import com.eignex.klause.lowering.PolynomialRealLowering
import com.eignex.klause.lowering.lowerQuadraticObjective
import com.eignex.klause.lowering.polynomialSourceCheckpoint
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.foldGraph
import com.eignex.util.numbers.BigFraction

internal object SmtLibQuadraticObjective {
    fun capture(
        expression: PolynomialExpression,
        integers: Map<String, Int>,
        reals: Map<String, Int>,
        boolCount: Int,
        numericCount: Int,
        conditionals: List<PolynomialConditional>,
        cancellation: ExecutionControl,
    ): QuadraticObjectiveSpec {
        val variables = mutableMapOf<Int, QuadraticVariable>()
        for ((index, coordinate) in integers.values.withIndex()) {
            cancellation.polynomialSourceCheckpoint()
            variables[coordinate] = QuadraticVariable.Int(SourceIntId(index))
        }
        for ((index, coordinate) in reals.values.withIndex()) {
            cancellation.polynomialSourceCheckpoint()
            variables[coordinate] = QuadraticVariable.Real(SourceRealId(index))
        }
        val virtual = (0 until boolCount).associateWith { id ->
            cancellation.polynomialSourceCheckpoint()
            if (numericCount > Int.MAX_VALUE - id) smtUnsupported("quadratic objective coordinate limit")
            val coordinate = numericCount + id
            variables[coordinate] = QuadraticVariable.Bool(SourceBoolId(id))
            PolynomialExpression.Variable(SourceRealId(coordinate))
        }
        val replacements = mutableMapOf<Int, PolynomialExpression>()
        for (conditional in conditionals) {
            cancellation.polynomialSourceCheckpoint()
            var condition = conditional.condition
            var whenTrue = conditional.whenTrue
            var whenFalse = conditional.whenFalse
            if (condition is PolynomialRealFormula.Not) {
                condition = condition.operand
                val swapped = whenTrue
                whenTrue = whenFalse
                whenFalse = swapped
            }
            if (condition !is PolynomialRealFormula.BooleanVariable || condition.id.index !in virtual) continue
            replacements[conditional.coordinate] = PolynomialExpression.Sum(listOf(
                whenFalse, PolynomialExpression.Product(listOf(
                    virtual.getValue(condition.id.index), PolynomialExpression.Sum(listOf(
                        whenTrue, PolynomialExpression.Product(listOf(
                            PolynomialRealLowering.constant(BigFraction.MINUS_ONE), whenFalse,
                        )),
                    )),
                )),
            ))
        }
        val expanded: PolynomialExpression = foldGraph(expression, { cancellation.polynomialSourceCheckpoint() }, {
            (it as? PolynomialExpression.Variable)?.let { variable -> listOfNotNull(replacements[variable.id.index]) }
                ?: it.children()
        }) { node, operands ->
            when (node) {
                is PolynomialExpression.Constant -> node
                is PolynomialExpression.Variable -> operands.singleOrNull() ?: node
                is PolynomialExpression.Sum -> PolynomialExpression.Sum(operands)
                is PolynomialExpression.Product -> PolynomialExpression.Product(operands)
                is PolynomialExpression.Power -> PolynomialExpression.Power(operands.single(), node.exponent)
            }
        }
        return lowerQuadraticObjective(expanded, variables, cancellation)
            ?: smtUnsupported("objective must be quadratic over original source coordinates")
    }
}
