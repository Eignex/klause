package com.eignex.klause.arithmetic.json

import com.eignex.klause.util.ExactRealExpression
import com.eignex.klause.util.ExactRealFunction
import com.eignex.klause.util.ExactRealValue
import com.eignex.klause.util.RationalPolynomial
import com.eignex.klause.util.children
import com.eignex.klause.util.foldTree
import com.eignex.util.numbers.BigFraction
import kotlinx.serialization.KSerializer
import kotlinx.serialization.SerialName
import kotlinx.serialization.Serializable
import kotlinx.serialization.encoding.Decoder
import kotlinx.serialization.encoding.Encoder

@Serializable
private class ExactRealDocument(val expression: List<ExactRealNode>)

@Serializable
internal sealed interface ExactRealNode {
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
internal class RootTerm(
    val exponent: Int,
    @Serializable(with = BigFractionSerializer::class) val coefficient: BigFraction,
)

internal object ExactRealBinarySerializer : KSerializer<ExactRealValue> {
    private val serializer = ExactRealDocument.serializer()
    override val descriptor = serializer.descriptor

    override fun serialize(encoder: Encoder, value: ExactRealValue) =
        encoder.encodeSerializableValue(serializer, ExactRealDocument(value.expression.toNodes()))

    override fun deserialize(decoder: Decoder): ExactRealValue {
        val nodes = decoder.decodeSerializableValue(serializer).expression
        return ExactRealDecoder().apply { nodes.forEach(::add) }.value()
    }
}

// Postorder keeps codec stack usage independent of expression depth.
private fun ExactRealExpression.toNodes(): List<ExactRealNode> {
    val result = ArrayList<ExactRealNode>()
    foldTree(this, {}, { it.children() }) { node, _ ->
        result.add(
            when (node) {
                is ExactRealExpression.Algebraic -> node.value.rational?.let(ExactRealNode::Rational)
                    ?: polynomialRootNode(node.value.definingPolynomial, node.value.rootIndex)

                is ExactRealExpression.Root -> polynomialRootNode(node.definingPolynomial, node.rootIndex)

                ExactRealExpression.Pi -> ExactRealNode.Pi

                is ExactRealExpression.Function -> ExactRealNode.Function(node.function)

                is ExactRealExpression.Sum -> ExactRealNode.Sum(node.operands.size)

                is ExactRealExpression.Product -> ExactRealNode.Product(node.operands.size)

                is ExactRealExpression.Power -> ExactRealNode.Power(node.exponent)
            },
        )
    }
    return result
}

private fun polynomialRootNode(polynomial: RationalPolynomial, rootIndex: Int): ExactRealNode {
    if (!polynomial.sparse) return ExactRealNode.DenseRoot(polynomial.coefficients, rootIndex)
    val terms = buildList {
        polynomial.forEachCoefficient { exponent, coefficient ->
            if (!coefficient.isZero) add(RootTerm(exponent, coefficient))
        }
    }
    return ExactRealNode.SparseRoot(terms, rootIndex)
}

// Rebuilds an expression from its nodes in postorder.
internal class ExactRealDecoder {
    private val stack = ArrayList<ExactRealExpression>()

    fun add(node: ExactRealNode) {
        val operands = stack.popOperands(node.arity())
        val expression = when (node) {
            is ExactRealNode.Rational -> decodedRational(node.value)
            is ExactRealNode.DenseRoot -> decodedRoot(node.coefficients, node.index)
            is ExactRealNode.SparseRoot -> {
                val terms = SparseRootTerms()
                for (term in node.terms) terms.add(term.exponent, term.coefficient)
                decodedRoot(terms.toCoefficients(), node.index)
            }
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
