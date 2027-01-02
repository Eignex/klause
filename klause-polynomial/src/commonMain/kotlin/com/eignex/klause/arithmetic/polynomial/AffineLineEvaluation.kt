package com.eignex.klause.arithmetic.polynomial

import com.eignex.klause.util.AlgebraicReal
import com.eignex.klause.util.real.RationalPolynomial
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.powerBySquaring

internal class AffineLineEvaluation(
    base: List<BigFraction>,
    direction: List<BigFraction>,
    private val algebraic: AlgebraicArithmetic,
) {
    private val arithmetic = algebraic.arithmetic
    private val univariate = RationalPolynomialArithmetic(arithmetic)

    init {
        arithmetic.step()
        require(base.size == direction.size)
    }

    private val coordinates = List(base.size) { id ->
        arithmetic.step()
        RationalPolynomial(listOf(base[id], direction[id]))
    }
    private val powers = HashMap<Pair<Int, Int>, RationalPolynomial>()
    private val images = HashMap<Polynomial, RationalPolynomial>()

    fun at(parameter: AlgebraicReal): Point = Point(parameter)

    inner class Point internal constructor(private val parameter: AlgebraicReal) {
        init {
            arithmetic.step()
        }

        val coordinateCount: Int get() = coordinates.size

        fun coordinate(variable: Int): AlgebraicReal = algebraic.evaluate(coordinates[variable], parameter)

        fun sign(polynomial: Polynomial): Int = algebraic.signAt(image(polynomial), parameter)

        fun evaluate(polynomial: Polynomial): AlgebraicReal = algebraic.evaluate(image(polynomial), parameter)
    }

    private fun image(polynomial: Polynomial): RationalPolynomial {
        arithmetic.step()
        images[polynomial]?.let { return it }
        var result = RationalPolynomial.ZERO
        for ((monomial, coefficient) in polynomial.terms) {
            arithmetic.step()
            var term = RationalPolynomial(listOf(coefficient))
            for (variable in monomial.variables) {
                term = univariate.multiply(term, power(variable, monomial.exponent(variable)))
            }
            result = univariate.add(result, term)
        }
        arithmetic.step()
        images[polynomial] = result
        return result
    }

    private fun power(variable: Int, exponent: Int): RationalPolynomial {
        arithmetic.step()
        require(variable in coordinates.indices && exponent >= 0)
        val key = variable to exponent
        powers[key]?.let { return it }
        val base = coordinates[variable]
        if (base.degree <= 0) {
            arithmetic.admitRationalPower(base[0], exponent)
        } else if (base[0].isZero) {
            arithmetic.admitRationalPower(base[1], exponent)
        }
        val result = powerBySquaring(base, RationalPolynomial.ONE, exponent, arithmetic::step) { a, b ->
            univariate.multiply(a, b)
        }
        arithmetic.step()
        powers[key] = result
        return result
    }
}
