package com.eignex.klause.theory.qfnra

import com.eignex.klause.arithmetic.polynomial.PolynomialArithmetic
import com.eignex.klause.arithmetic.quadratic.CheckedQuadraticOptimum
import com.eignex.klause.arithmetic.quadratic.QuadraticControl
import com.eignex.klause.formats.smtlib.SmtLibPolynomial
import com.eignex.klause.formats.smtlib.SmtLibPolynomialProblem
import com.eignex.klause.ir.PolynomialExpression
import com.eignex.klause.ir.SourceRealId
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNotNull
import kotlin.test.assertNull

class ConvexPolynomialOptimumTest {
    @Test
    fun `numerical reconstruction should retain an exact source affine boundary`() {
        val source = SmtLibPolynomial.parse("(declare-const x Real) (assert (>= x 2)) (check-sat)")
        val objective = PolynomialExpression.Power(PolynomialExpression.Variable(SourceRealId(0)), 2)

        val result = source.convexOptimum(objective)

        assertEquals(BigFraction.ofLong(4), assertNotNull(result).bound.value)
        assertEquals(BigFraction.ofLong(2), result.point.single())
    }

    @Test
    fun `source strictness should prevent numerical boundary attainment`() {
        val source = SmtLibPolynomial.parse("(declare-const x Real) (assert (> x 2)) (check-sat)")
        val objective = PolynomialExpression.Power(PolynomialExpression.Variable(SourceRealId(0)), 2)

        val result = source.convexOptimum(objective)

        assertNull(result)
    }

    @Test
    fun `polynomial constraints should require the exact image fallback`() {
        val source = SmtLibPolynomial.parse("(declare-const x Real) (assert (= (* x x) 2)) (check-sat)")
        val objective = PolynomialExpression.Power(PolynomialExpression.Variable(SourceRealId(0)), 2)

        val result = source.convexOptimum(objective)

        assertNull(result)
    }

    @Test
    fun `nonconvex source objective should not receive a convex certificate`() {
        val source = SmtLibPolynomial.parse("(declare-const x Real) (assert (and (>= x (- 1)) (<= x 1))) (check-sat)")
        val objective = PolynomialExpression.Product(
            listOf(
                PolynomialExpression.Constant.of(BigFraction.MINUS_ONE.num),
                PolynomialExpression.Power(PolynomialExpression.Variable(SourceRealId(0)), 2),
            ),
        )

        val result = source.convexOptimum(objective)

        assertNull(result)
    }

    private fun SmtLibPolynomialProblem.convexOptimum(objective: PolynomialExpression): CheckedQuadraticOptimum? {
        val control = QuadraticControl()
        return polynomialQuadraticModel(formula, objective, realCount, emptyMap(), PolynomialArithmetic(), control)
            ?.let { tryConvexCompactOptimum(it, control) }
    }
}
