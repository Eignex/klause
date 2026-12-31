package com.eignex.klause.ir

import com.eignex.klause.InternalKlauseApi
import com.eignex.util.graph.foldGraph
import com.eignex.util.graph.graphsEqual
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.div
import com.eignex.util.numbers.gcd
import com.eignex.util.numbers.isZero
import com.eignex.util.numbers.signum
import com.eignex.util.numbers.unaryMinus

/** Immutable engine-neutral polynomial syntax over the coordinate scope supplied by its owner. */
sealed interface PolynomialExpression {
    /** Reduced rational coefficient with a positive denominator. */
    class Constant private constructor(
        /** Exact numerator. */
        val numerator: BigInt,
        /** Exact positive denominator. */
        val denominator: BigInt,
    ) : PolynomialExpression {
        override fun equals(other: Any?): Boolean =
            this === other || (other is Constant && numerator == other.numerator && denominator == other.denominator)

        override fun hashCode(): Int = 31 * numerator.hashCode() + denominator.hashCode()

        @InternalKlauseApi
        fun fraction(): BigFraction = BigFraction.of(numerator, denominator)

        /** Exact coefficient construction. */
        companion object {
            /** Normalize a rational coefficient without floating conversion. */
            fun of(numerator: BigInt, denominator: BigInt = BIG_ONE): Constant {
                require(!denominator.isZero()) { "zero polynomial coefficient denominator" }
                val divisor = numerator.gcd(denominator)
                val sign = if (denominator.signum() < 0) -divisor else divisor
                return Constant(numerator / sign, denominator / sign)
            }

            @InternalKlauseApi
            fun of(value: BigFraction): Constant = Constant(value.num, value.den)
        }
    }

    /** A coordinate in the owning source or private projection scope. */
    data class Variable(
        /** Typed coordinate within that scope. */
        val id: SourceRealId,
    ) : PolynomialExpression

    /** An ordered sum; an empty sum denotes zero. */
    class Sum(operands: List<PolynomialExpression>) : PolynomialExpression {
        private val values = operands.toTypedArray()

        /** Captured operands in syntax order. */
        val operands: List<PolynomialExpression> get() = values.toList()
        override fun equals(other: Any?): Boolean = other is Sum && polynomialExpressionsEqual(this, other)
        private val hash = 31 * values.contentHashCode() + 1
        override fun hashCode(): Int = hash
    }

    /** An ordered product; an empty product denotes one. */
    class Product(operands: List<PolynomialExpression>) : PolynomialExpression {
        private val values = operands.toTypedArray()

        @InternalKlauseApi
        val operandCount: Int get() = values.size

        /** Captured operands in syntax order. */
        val operands: List<PolynomialExpression> get() = values.toList()
        override fun equals(other: Any?): Boolean = other is Product && polynomialExpressionsEqual(this, other)
        private val hash = 31 * values.contentHashCode() + 2
        override fun hashCode(): Int = hash
    }

    /** A nonnegative fixed integer exponent in neutral polynomial syntax. */
    class Power(
        /** Base expression. */
        val base: PolynomialExpression,
        /** Nonnegative exponent. */
        val exponent: Int,
    ) : PolynomialExpression {
        private val hash = 31 * base.hashCode() + exponent
        override fun hashCode(): Int = hash
        override fun equals(other: Any?): Boolean = other is Power && polynomialExpressionsEqual(this, other)
        init {
            require(exponent >= 0) { "negative polynomial exponent" }
        }
    }
}

@InternalKlauseApi
fun PolynomialExpression.children(): List<PolynomialExpression> = when (this) {
    is PolynomialExpression.Sum -> operands
    is PolynomialExpression.Product -> operands
    is PolynomialExpression.Power -> listOf(base)
    is PolynomialExpression.Constant, is PolynomialExpression.Variable -> emptyList()
}

@InternalKlauseApi
fun PolynomialExpression.remap(remap: VarRemap): PolynomialExpression =
    foldGraph(this, {}, { it.children() }) { node, operands ->
        when (node) {
            is PolynomialExpression.Constant -> node
            is PolynomialExpression.Variable -> PolynomialExpression.Variable(
                requireNotNull(remap.real(node.id)) { "removed polynomial variable" },
            )
            is PolynomialExpression.Power -> PolynomialExpression.Power(operands.single(), node.exponent)
            is PolynomialExpression.Sum -> PolynomialExpression.Sum(operands)
            is PolynomialExpression.Product -> PolynomialExpression.Product(operands)
        }
    }

private fun polynomialExpressionsEqual(left: PolynomialExpression, right: PolynomialExpression): Boolean =
    polynomialExpressionsEqual(left, right, onTraverse = null)

@InternalKlauseApi
fun polynomialExpressionsEqual(
    left: PolynomialExpression,
    right: PolynomialExpression,
    onTraverse: (() -> Unit)?,
): Boolean = left === right || (
    left.hashCode() == right.hashCode() &&
        graphsEqual(left, right, { it.children() }) { first, second ->
            onTraverse?.invoke()
            sameExpressionNode(first, second)
        }
    )

private fun sameExpressionNode(first: PolynomialExpression, second: PolynomialExpression): Boolean = when (first) {
    is PolynomialExpression.Constant -> first == second
    is PolynomialExpression.Variable -> first == second
    is PolynomialExpression.Power -> second is PolynomialExpression.Power &&
        first.exponent == second.exponent && first.hashCode() == second.hashCode()
    is PolynomialExpression.Sum -> second is PolynomialExpression.Sum &&
        first.hashCode() == second.hashCode()
    is PolynomialExpression.Product -> second is PolynomialExpression.Product &&
        first.hashCode() == second.hashCode()
}
