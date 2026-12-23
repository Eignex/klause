package com.eignex.klause.lowering

import com.eignex.klause.ir.PolynomialExpression
import com.eignex.klause.ir.QuadraticCoefficient
import com.eignex.klause.ir.QuadraticObjectiveSpec
import com.eignex.klause.ir.QuadraticObjectiveTerm
import com.eignex.klause.ir.QuadraticVariable
import com.eignex.klause.ir.children
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.foldGraph
import com.eignex.util.numbers.BigFraction

private typealias QuadraticTerms = Map<List<Int>, BigFraction>

internal fun lowerQuadraticObjective(
    expression: PolynomialExpression,
    sourceVariables: Map<Int, QuadraticVariable>,
    cancellation: ExecutionControl = ExecutionControl.Never,
): QuadraticObjectiveSpec? {
    fun step() = cancellation.polynomialSourceCheckpoint(1)
    fun add(target: MutableMap<List<Int>, BigFraction>, powers: List<Int>, coefficient: BigFraction) {
        step()
        val combined = (target[powers] ?: BigFraction.ZERO) + coefficient
        if (combined == BigFraction.ZERO) target.remove(powers) else target[powers] = combined
    }
    fun multiply(left: QuadraticTerms, right: QuadraticTerms): QuadraticTerms? {
        val result = LinkedHashMap<List<Int>, BigFraction>()
        for ((first, a) in left) {
            for ((second, b) in right) {
                step()
                if (first.size + second.size > 2) return null
                add(result, (first + second).sorted(), a * b)
            }
        }
        return result
    }
    val unit: QuadraticTerms = mapOf(emptyList<Int>() to BigFraction.ONE)
    val terms: QuadraticTerms = foldGraph(expression, { step() }, { it.children() }) { node, operands ->
        when (node) {
            is PolynomialExpression.Constant -> {
                val value = BigFraction.of(node.numerator, node.denominator)
                if (value == BigFraction.ZERO) emptyMap() else mapOf(emptyList<Int>() to value)
            }
            is PolynomialExpression.Variable -> {
                if (node.id.index !in sourceVariables) return null
                mapOf(listOf(node.id.index) to BigFraction.ONE)
            }
            is PolynomialExpression.Sum -> LinkedHashMap<List<Int>, BigFraction>().also { result ->
                for (operand in operands) {
                    for ((powers, coefficient) in operand) {
                        add(result, powers, coefficient)
                    }
                }
            }
            is PolynomialExpression.Product -> {
                var product = unit
                for (operand in operands) product = multiply(product, operand) ?: return null
                product
            }
            is PolynomialExpression.Power -> {
                var power = unit
                var factor = operands.single()
                var exponent = node.exponent
                while (exponent > 0) {
                    step()
                    if (exponent and 1 != 0) power = multiply(power, factor) ?: return null
                    exponent = exponent ushr 1
                    if (exponent > 0) factor = multiply(factor, factor) ?: return null
                }
                power
            }
        }
    }
    val constant = terms[emptyList()] ?: BigFraction.ZERO
    val objective = terms.filterKeys { it.isNotEmpty() }.map { (powers, coefficient) ->
        step()
        QuadraticObjectiveTerm(
            QuadraticCoefficient.of(coefficient.num, coefficient.den), sourceVariables.getValue(powers[0]),
            powers.getOrNull(1)?.let(sourceVariables::getValue),
        )
    }
    step()
    return QuadraticObjectiveSpec(objective, QuadraticCoefficient.of(constant.num, constant.den))
}
