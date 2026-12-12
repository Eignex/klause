package com.eignex.klause.arithmetic.json

import com.eignex.klause.arithmetic.polynomial.AlgebraicArithmetic
import com.eignex.klause.arithmetic.polynomial.PolynomialArithmetic
import com.eignex.klause.arithmetic.polynomial.PolynomialInterrupted
import com.eignex.klause.arithmetic.polynomial.PolynomialResourceLimit
import com.eignex.klause.arithmetic.polynomial.RationalPolynomial
import com.eignex.klause.arithmetic.polynomial.SparseCoefficients
import com.eignex.klause.arithmetic.real.ExactRealArithmetic
import com.eignex.klause.arithmetic.real.ExactRealValue
import com.eignex.klause.arithmetic.real.RealCertificationUnavailable
import com.eignex.klause.arithmetic.real.RealDomainInvalid
import com.eignex.klause.arithmetic.transcendental.TranscendentalArithmetic
import com.eignex.klause.arithmetic.transcendental.TranscendentalInterrupted
import com.eignex.klause.arithmetic.transcendental.TranscendentalResourceLimit
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.MutableIntObjectMap
import com.eignex.util.numbers.BigFraction

internal fun requireExactRealDepth(depth: Int) {
    require(depth <= 128) { "exact real expression is too deep" }
}

internal class ExactRealDecoding {
    private var polls = 0
    private val stop = ExecutionControl { ++polls > 100000 }
    private val algebraic = AlgebraicArithmetic(PolynomialArithmetic(stop))
    val arithmetic = ExactRealArithmetic(TranscendentalArithmetic(stop, maximumWork = 100000), algebraic)

    fun checkpoint() {
        if (stop()) throw PolynomialInterrupted()
    }

    fun root(coefficients: List<BigFraction>, index: Int): ExactRealValue {
        require(index > 0) { "root index must be positive" }
        val roots = algebraic.roots(RationalPolynomial(coefficients))
        require(index <= roots.size) { "root index exceeds the number of distinct real roots" }
        return arithmetic.scalar(roots[index - 1])
    }
}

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

internal fun decodeExactReal(block: ExactRealDecoding.() -> ExactRealValue): ExactRealValue = try {
    ExactRealDecoding().block()
} catch (error: RealDomainInvalid) {
    invalidExactReal("exact real function domain is invalid", error)
} catch (error: RealCertificationUnavailable) {
    invalidExactReal("exact real function domain could not be certified", error)
} catch (error: PolynomialInterrupted) {
    invalidExactReal("exact real decoding allowance exceeded", error)
} catch (error: PolynomialResourceLimit) {
    invalidExactReal("exact real polynomial representation limit exceeded", error)
} catch (error: TranscendentalInterrupted) {
    invalidExactReal("exact real decoding allowance exceeded", error)
} catch (error: TranscendentalResourceLimit) {
    invalidExactReal("exact real analytic representation limit exceeded", error)
}

internal fun invalidExactReal(message: String, cause: Throwable? = null): Nothing =
    throw IllegalArgumentException(message, cause)
