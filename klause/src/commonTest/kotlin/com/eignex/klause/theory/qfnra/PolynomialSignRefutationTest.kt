package com.eignex.klause.theory.qfnra

import com.eignex.klause.arithmetic.polynomial.PolynomialArithmetic
import com.eignex.klause.formats.smtlib.SmtLibPolynomial
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse

class PolynomialSignRefutationTest {
    @Test
    fun `strict source signs refute incompatible polynomial signs`() {
        for ((assertions, expected) in listOf(
            "(> x 0) (> y 0) (= (+ (* x x y) (* x y y)) 0)" to true,
            "(< x 0) (< y 0) (< (* x y) 0)" to true,
            "(< x 0) (> y 0) (>= (* x y) 0)" to true,
            "(distinct x 0) (= (* x x) 0)" to true,
            "(>= x 0) (= (* x x) 0)" to false,
            "(<= x 0) (= (* x x) 0)" to false,
            "(= x 0) (> (* x y) 0)" to true,
            "(= x 0) (= (* x y) 0)" to false,
            "(not (<= x 0)) (= (* x x) 0)" to true,
            "(not (> x 0)) (= (* x x) 0)" to false,
            "(> x 0) (> y 0) (= (- (* x x) (* y y)) 0)" to false,
            "(> x 0) (< x 0)" to true,
            "(= (- x) 0) (distinct (* x x) 0)" to true,
            "(< (* x x) 0)" to true,
            "(<= (* x x) 0)" to false,
        )) {
            val source = SmtLibPolynomial.parse(
                "(declare-const x Real) (declare-const y Real) (assert (and $assertions))",
            )
            val arithmetic = PolynomialArithmetic()
            val formula = PolynomialFormula.normalize(source.formula, arithmetic)

            val refuted = refutePolynomialSigns(formula, arithmetic, 128, 2048)

            assertEquals(expected, refuted, assertions)
        }
    }

    @Test
    fun `guarded signs cannot refute a feasible alternative`() {
        val source = SmtLibPolynomial.parse(
            "(declare-const x Real) (assert (or (and (> x 0) (= (* x x) 0)) (= x 0)))",
        )
        val arithmetic = PolynomialArithmetic()
        val formula = PolynomialFormula.normalize(source.formula, arithmetic)

        val refuted = refutePolynomialSigns(formula, arithmetic, 128, 2048)

        assertFalse(refuted)
    }

    @Test
    fun `incomplete admission retains no refutation`() {
        val source = SmtLibPolynomial.parse(
            "(declare-const x Real) (assert (and (> x 0) (= (* x x) 0)))",
        )
        val arithmetic = PolynomialArithmetic()
        val formula = PolynomialFormula.normalize(source.formula, arithmetic)

        for ((atoms, terms) in listOf(1 to 2048, 128 to 1)) {
            assertFalse(refutePolynomialSigns(formula, arithmetic, atoms, terms))
        }
    }
}
