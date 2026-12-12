package com.eignex.klause.arithmetic.json

import com.eignex.klause.arithmetic.polynomial.AlgebraicReal
import com.eignex.klause.arithmetic.real.ExactRealExpression
import com.eignex.klause.arithmetic.real.ExactRealFunction
import com.eignex.klause.arithmetic.real.ExactRealValue
import com.eignex.util.numbers.BigFraction
import kotlinx.serialization.KSerializer
import kotlinx.serialization.SerialName
import kotlinx.serialization.Serializable
import kotlinx.serialization.encoding.Decoder
import kotlinx.serialization.encoding.Encoder

@Serializable
private class ExactRealDocument(val expression: List<ExactRealNode>)

@Serializable
private sealed interface ExactRealNode {
    @Serializable
    @SerialName("rational")
    class Rational(@Serializable(with = BigFractionSerializer::class) val value: BigFraction) : ExactRealNode

    @Serializable
    @SerialName("denseRoot")
    class DenseRoot(
        val coefficients: List<
            @Serializable(with = BigFractionSerializer::class)
            BigFraction,
            >,
        val index: Int,
    ) : ExactRealNode

    @Serializable
    @SerialName("sparseRoot")
    class SparseRoot(val terms: List<RootTerm>, val index: Int) : ExactRealNode

    @Serializable
    @SerialName("pi")
    data object Pi : ExactRealNode

    @Serializable
    @SerialName("function")
    class Function(val function: ExactRealFunction) : ExactRealNode

    @Serializable
    @SerialName("sum")
    class Sum(val operands: Int) : ExactRealNode

    @Serializable
    @SerialName("product")
    class Product(val operands: Int) : ExactRealNode

    @Serializable
    @SerialName("power")
    class Power(val exponent: Int) : ExactRealNode
}

@Serializable
private class RootTerm(
    val exponent: Int,
    @Serializable(with = BigFractionSerializer::class) val coefficient: BigFraction,
)

internal object ExactRealBinarySerializer : KSerializer<ExactRealValue> {
    private val serializer = ExactRealDocument.serializer()
    override val descriptor = serializer.descriptor

    override fun serialize(encoder: Encoder, value: ExactRealValue) =
        encoder.encodeSerializableValue(serializer, ExactRealDocument(value.expression.toNodes()))

    override fun deserialize(decoder: Decoder): ExactRealValue =
        decoder.decodeSerializableValue(serializer).expression.toValue()
}

// Postorder keeps codec stack usage independent of expression depth.
private fun ExactRealExpression.toNodes(): List<ExactRealNode> = buildList {
    val append = DeepRecursiveFunction<ExactRealExpression, Unit> { expression ->
        val node = when (expression) {
            is ExactRealExpression.Algebraic -> expression.value.toNode()
            ExactRealExpression.Pi -> ExactRealNode.Pi

            is ExactRealExpression.Function -> {
                callRecursive(expression.argument)
                ExactRealNode.Function(expression.function)
            }

            is ExactRealExpression.Sum -> {
                val operands = expression.operands
                operands.forEach { callRecursive(it) }
                ExactRealNode.Sum(operands.size)
            }

            is ExactRealExpression.Product -> {
                val operands = expression.operands
                operands.forEach { callRecursive(it) }
                ExactRealNode.Product(operands.size)
            }

            is ExactRealExpression.Power -> {
                callRecursive(expression.base)
                ExactRealNode.Power(expression.exponent)
            }
        }
        add(node)
    }
    append(this@toNodes)
}

private fun AlgebraicReal.toNode(): ExactRealNode {
    rational?.let { return ExactRealNode.Rational(it) }
    if (!definingPolynomial.sparse) return ExactRealNode.DenseRoot(definingCoefficients, rootIndex)
    val terms = buildList {
        definingPolynomial.forEachCoefficient { exponent, coefficient ->
            if (!coefficient.isZero) add(RootTerm(exponent, coefficient))
        }
    }
    return ExactRealNode.SparseRoot(terms, rootIndex)
}

private fun List<ExactRealNode>.toValue(): ExactRealValue = decodeExactReal {
    val stack = ArrayList<DecodedNode>()
    for (node in this@toValue) {
        val operands = stack.popOperands(node.arity())
        val depth = 1 + (operands.maxOfOrNull { it.depth } ?: -1)
        requireExactRealDepth(depth)
        val value = when (node) {
            is ExactRealNode.Rational -> arithmetic.rational(node.value)

            is ExactRealNode.DenseRoot -> {
                val coefficients = node.coefficients
                require(coefficients.size >= 2 && !coefficients.last().isZero) {
                    "root requires a nonconstant polynomial with nonzero leading coefficient"
                }
                coefficients.forEach { checkpoint() }
                root(coefficients, node.index)
            }

            is ExactRealNode.SparseRoot -> {
                val terms = SparseRootTerms()
                for (term in node.terms) {
                    checkpoint()
                    terms.add(term.exponent, term.coefficient)
                }
                root(terms.toCoefficients(), node.index)
            }

            ExactRealNode.Pi -> arithmetic.pi()
            is ExactRealNode.Function -> arithmetic.function(node.function, operands.single().value)
            is ExactRealNode.Sum -> arithmetic.add(operands.map { it.value })
            is ExactRealNode.Product -> arithmetic.multiply(operands.map { it.value })
            is ExactRealNode.Power -> {
                require(node.exponent >= 0) { "power exponent must be nonnegative" }
                arithmetic.power(operands.single().value, node.exponent)
            }
        }
        stack.add(DecodedNode(value, depth))
    }
    require(stack.size == 1) { "expected one exact real expression" }
    stack.single().value
}

private fun ExactRealNode.arity(): Int = when (this) {
    is ExactRealNode.Function, is ExactRealNode.Power -> 1
    is ExactRealNode.Sum -> operands
    is ExactRealNode.Product -> operands
    else -> 0
}

private class DecodedNode(val value: ExactRealValue, val depth: Int)

private fun MutableList<DecodedNode>.popOperands(count: Int): List<DecodedNode> {
    require(count in 0..size) { "invalid exact real operand count $count" }
    if (count == 0) return emptyList()
    val operands = subList(size - count, size)
    return operands.toList().also { operands.clear() }
}
