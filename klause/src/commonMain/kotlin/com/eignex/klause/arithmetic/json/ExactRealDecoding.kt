package com.eignex.klause.arithmetic.json

import com.eignex.klause.arithmetic.polynomial.AlgebraicArithmetic
import com.eignex.klause.arithmetic.polynomial.RationalPolynomial
import com.eignex.klause.arithmetic.polynomial.SparseCoefficients
import com.eignex.klause.arithmetic.real.ExactRealExpression
import com.eignex.klause.arithmetic.real.ExactRealValue
import com.eignex.util.collections.MutableIntObjectMap
import com.eignex.util.numbers.BigFraction

internal object ExactRealDecoding

internal class SparseRootTerms {
    private val coefficients = MutableIntObjectMap<BigFraction>()
    private var greatest = -1

    fun add(exponent: Int, coefficient: BigFraction) {
        require(exponent > greatest && exponent < Int.MAX_VALUE) {
            "root exponents must be nonnegative, representable and strictly increasing"
        }
        require(!coefficient.isZero) { "root terms must have nonzero coefficients" }
        coefficients.put(exponent, coefficient)
        greatest = exponent
    }

    fun toCoefficients(): List<BigFraction> {
        require(greatest > 0) { "root requires a nonconstant polynomial" }
        return SparseCoefficients(greatest + 1, BigFraction.ZERO, coefficients)
    }
}

internal fun decodedRational(value: BigFraction): ExactRealExpression =
    ExactRealExpression.Algebraic(AlgebraicArithmetic().rational(value))

internal fun decodedRoot(coefficients: List<BigFraction>, index: Int): ExactRealExpression.Root {
    require(index > 0) { "root index must be positive" }
    require(coefficients.size >= 2 && !coefficients.last().isZero) {
        "root requires a nonconstant polynomial with nonzero leading coefficient"
    }
    return ExactRealExpression.Root(RationalPolynomial(coefficients), index)
}

internal fun decodedExactReal(expression: ExactRealExpression): ExactRealValue = when (expression) {
    is ExactRealExpression.Algebraic, ExactRealExpression.Pi -> ExactRealValue(expression, certified = true)
    else -> ExactRealValue(expression, certified = false)
}

internal fun invalidExactReal(message: String, cause: Throwable? = null): Nothing =
    throw IllegalArgumentException(message, cause)
