package com.eignex.klause.formats.smtlib

import com.eignex.klause.arithmetic.polynomial.AlgebraicArithmetic
import com.eignex.klause.util.AlgebraicReal
import com.eignex.klause.util.RationalInterval
import com.eignex.klause.util.RationalPolynomial
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.parseBigInt
import com.eignex.util.numbers.times
import com.eignex.util.numbers.unaryMinus
import kotlin.test.Test
import kotlin.test.assertEquals

class SmtExactValueTest {
    @Test
    fun `algebraic roots with rational values should render as rational terms`() {
        val roots = AlgebraicArithmetic().roots(RationalPolynomial.of(-1, 0, 1))

        val terms = roots.map { smtAlgebraicTerm(it) }

        assertEquals(listOf("(- 1.0)", "1.0"), terms)
    }

    @Test
    fun `irrational roots should keep their algebraic terms`() {
        val roots = AlgebraicArithmetic().roots(RationalPolynomial.of(-2, 0, 1))

        val terms = roots.map { smtAlgebraicTerm(it) }

        assertEquals(listOf("(root-obj (+ (- 2) (* 1 (^ x 2))) 1)", "(root-obj (+ (- 2) (* 1 (^ x 2))) 2)"), terms)
    }

    @Test
    fun `an objective value should render as a plain number unless it is irrational`() {
        val rational = AlgebraicArithmetic().roots(RationalPolynomial.of(-1, 0, 4))
        val irrational = AlgebraicArithmetic().roots(RationalPolynomial.of(-2, 0, 1)).last()

        assertEquals(listOf("-1/2", "1/2"), rational.map(::smtObjectiveText))
        assertEquals("(root-obj (+ (- 2) (* 1 (^ x 2))) 2)", smtObjectiveText(irrational))
    }

    @Test
    fun `rational roots beyond the recognition allowance should keep their algebraic terms`() {
        val root = parseBigInt("1" + "0".repeat(400))
        val square = root * root
        val value = AlgebraicReal(
            RationalPolynomial(listOf(BigFraction.ofInteger(-square), BigFraction.ZERO, BigFraction.ONE)),
            2,
            RationalInterval(BigFraction.ZERO, BigFraction.ofInteger(square)),
        )

        val term = smtAlgebraicTerm(value)

        assertEquals("(root-obj (+ (- $square) (* 1 (^ x 2))) 2)", term)
    }
}
