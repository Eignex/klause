package com.eignex.klause.arithmetic.json

import com.eignex.klause.util.ExactRealExpression
import com.eignex.klause.util.ExactRealFunction
import com.eignex.klause.util.ExactRealValue
import com.eignex.util.numbers.BigFraction

internal sealed interface ExactRealNode {
    class Rational(val value: BigFraction) : ExactRealNode

    class DenseRoot(val coefficients: List<BigFraction>, val index: Int) : ExactRealNode

    data object Pi : ExactRealNode

    class Function(val function: ExactRealFunction) : ExactRealNode

    class Sum(val operands: Int) : ExactRealNode

    class Product(val operands: Int) : ExactRealNode

    class Power(val exponent: Int) : ExactRealNode
}

// Rebuilds an expression from its nodes in postorder.
internal class ExactRealDecoder {
    private val stack = ArrayList<ExactRealExpression>()

    fun add(node: ExactRealNode) {
        val operands = stack.popOperands(node.arity())
        val expression = when (node) {
            is ExactRealNode.Rational -> decodedRational(node.value)
            is ExactRealNode.DenseRoot -> decodedRoot(node.coefficients, node.index)
            ExactRealNode.Pi -> ExactRealExpression.Pi
            is ExactRealNode.Function -> ExactRealExpression.Function(node.function, operands.single())
            is ExactRealNode.Sum -> ExactRealExpression.Sum(operands)
            is ExactRealNode.Product -> ExactRealExpression.Product(operands)
            is ExactRealNode.Power -> {
                require(node.exponent >= 0) { "power exponent must be nonnegative" }
                ExactRealExpression.Power(operands.single(), node.exponent)
            }
        }
        stack.add(expression)
    }

    fun value(): ExactRealValue {
        require(stack.size == 1) { "expected one exact real expression" }
        return decodedExactReal(stack.single())
    }
}

private fun ExactRealNode.arity(): Int = when (this) {
    is ExactRealNode.Function, is ExactRealNode.Power -> 1
    is ExactRealNode.Sum -> operands
    is ExactRealNode.Product -> operands
    else -> 0
}

private fun MutableList<ExactRealExpression>.popOperands(count: Int): List<ExactRealExpression> {
    require(count in 0..size) { "invalid exact real operand count $count" }
    if (count == 0) return emptyList()
    val operands = subList(size - count, size)
    return operands.toList().also { operands.clear() }
}
