package com.eignex.klause.solver.pipeline.polynomial

import com.eignex.klause.arithmetic.polynomial.AlgebraicArithmetic
import com.eignex.klause.ir.QuadraticObjectiveSpec
import com.eignex.klause.ir.QuadraticObjectiveTerm
import com.eignex.klause.ir.QuadraticVariable
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SourceRealId
import com.eignex.klause.util.real.RationalPolynomial
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals

class ExactQuadraticEvaluationTest {
    @Test
    fun `evaluateExact should square an algebraic root exactly`() {
        val arithmetic = AlgebraicArithmetic()
        val x = QuadraticVariable.Real(SourceRealId(0))
        val root = arithmetic.roots(RationalPolynomial.of(-2, 0, 1)).last()
        val objective = QuadraticObjectiveSpec(listOf(QuadraticObjectiveTerm(SemanticRational.ONE, x, x)))

        val value = objective.evaluateExact(arithmetic) { root }

        assertEquals(BigFraction.ofLong(2), value.rational)
    }

    @Test
    fun `evaluateExact should keep irrational cross term values`() {
        val arithmetic = AlgebraicArithmetic()
        val x = QuadraticVariable.Real(SourceRealId(0))
        val y = QuadraticVariable.Real(SourceRealId(1))
        val root = arithmetic.roots(RationalPolynomial.of(-2, 0, 1)).last()
        val objective = QuadraticObjectiveSpec(listOf(QuadraticObjectiveTerm(SemanticRational.ofLong(3), x, y)))

        val value = objective.evaluateExact(arithmetic) {
            if (it == x) root else arithmetic.rational(BigFraction.ofLong(2))
        }

        assertEquals(0, arithmetic.signAt(RationalPolynomial.of(-72, 0, 1), value))
        assertEquals(1, arithmetic.sign(value))
    }
}
