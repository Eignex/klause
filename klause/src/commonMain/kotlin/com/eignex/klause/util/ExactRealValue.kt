package com.eignex.klause.util

import com.eignex.util.numbers.BigFraction
import com.eignex.util.runtime.identityHash

/** Real analytic functions with exact real arguments; log requires a positive argument. */
enum class ExactRealFunction {
    /** Real exponential. */
    EXP,

    /** Natural logarithm on strictly positive reals. */
    LOG,

    /** Real sine in radians. */
    SIN,

    /** Real cosine in radians. */
    COS,

    /** Principal arctangent in radians. */
    ATAN,

    /** Principal inverse sine in radians, defined on the closed unit interval. */
    ASIN,

    /** Principal inverse cosine in radians, defined on the closed unit interval. */
    ACOS,

    /** Real logistic function, defined by `1 / (1 + exp(-x))`. */
    LOGISTIC,
}

internal val ExactRealFunction.inverseCircularZeroArgument: BigFraction?
    get() = when (this) {
        ExactRealFunction.ATAN, ExactRealFunction.ASIN -> BigFraction.ZERO
        ExactRealFunction.ACOS -> BigFraction.ONE
        else -> null
    }

/** Immutable mathematical expression describing one authoritative real coordinate. */
sealed interface ExactRealExpression {
    /** An exact rational or algebraic scalar. */
    data class Algebraic(
        /** Owned root metadata. */
        val value: AlgebraicReal,
    ) : ExactRealExpression

    /** Unisolated real root selection by one-based index over a nonconstant rational polynomial. */
    class Root internal constructor(
        internal val definingPolynomial: RationalPolynomial,
        /** One-based index among the defining polynomial's distinct real roots in increasing order. */
        val rootIndex: Int,
    ) : ExactRealExpression {
        init {
            require(definingPolynomial.degree > 0) { "root requires a nonconstant polynomial" }
            require(rootIndex > 0) { "root index must be positive" }
        }

        /** Captured exact rational coefficients in ascending exponent order. */
        val definingCoefficients: List<BigFraction> get() = definingPolynomial.coefficients

        /** Render this root selection with its defining coefficients and one-based index. */
        fun toExactString(): String {
            if (definingPolynomial.degree < DENSE_COEFFICIENT_SLOTS) {
                return "root($rootIndex;[${definingCoefficients.joinToString(",")}])"
            }
            return buildString {
                append("root(").append(rootIndex).append(";{")
                var first = true
                definingPolynomial.forEachCoefficient { exponent, coefficient ->
                    if (!coefficient.isZero) {
                        if (!first) append(',')
                        first = false
                        append(exponent).append(':').append(coefficient)
                    }
                }
                append("})")
            }
        }
    }

    /** The positive circle constant. */
    data object Pi : ExactRealExpression

    /** Exact function application; published values have checked domains. */
    data class Function(
        /** Function semantics. */
        val function: ExactRealFunction,
        /** Immutable authoritative argument. */
        val argument: ExactRealExpression,
    ) : ExactRealExpression

    /** Exact addition of all operands. */
    class Sum internal constructor(operands: List<ExactRealExpression>) : ExactRealExpression {
        private val captured = operands.toList()

        /** Independent operand list. */
        val operands: List<ExactRealExpression> get() = captured.toList()
    }

    /** Exact multiplication of all operands. */
    class Product internal constructor(operands: List<ExactRealExpression>) : ExactRealExpression {
        private val captured = operands.toList()

        /** Independent operand list. */
        val operands: List<ExactRealExpression> get() = captured.toList()
    }

    /** Nonnegative integer power. */
    @ConsistentCopyVisibility
    data class Power internal constructor(
        /** Exact base. */
        val base: ExactRealExpression,
        /** Nonnegative exponent. */
        val exponent: Int,
    ) : ExactRealExpression {
        init {
            require(exponent >= 0)
        }
    }
}

/** Owned exact real value whose expression retains transcendental coordinate authority. */
class ExactRealValue internal constructor(
    /** Immutable defining expression, including exact algebraic leaves. */
    val expression: ExactRealExpression,
    internal val certified: Boolean = true,
) {
    /** The algebraic value when the whole expression is a single algebraic leaf. */
    val algebraic: AlgebraicReal? get() = (expression as? ExactRealExpression.Algebraic)?.value

    /** Exact rational coordinate when the complete value has a point representation. */
    val rational: BigFraction? get() = algebraic?.rational
}

// Identity key avoids recursive data-class hashing on deeply nested exact-real expressions.
internal class ExactRealNodeIdentity(private val node: ExactRealExpression) {
    override fun hashCode(): Int = identityHash(node)
    override fun equals(other: Any?): Boolean = other is ExactRealNodeIdentity && node === other.node
}

// Bottom-up evaluation that computes each expression object once; `combine` receives the operand values in order.
internal inline fun <V> ExactRealExpression.evaluate(
    step: () -> Unit,
    combine: (ExactRealExpression, List<V>) -> V,
): V = HashMap<ExactRealNodeIdentity, V>().postOrder(this, ::ExactRealNodeIdentity, step, { it.children() }, combine)

internal fun ExactRealExpression.children(): List<ExactRealExpression> = when (this) {
    is ExactRealExpression.Function -> listOf(argument)
    is ExactRealExpression.Sum -> operands
    is ExactRealExpression.Product -> operands
    is ExactRealExpression.Power -> listOf(base)
    else -> emptyList()
}
