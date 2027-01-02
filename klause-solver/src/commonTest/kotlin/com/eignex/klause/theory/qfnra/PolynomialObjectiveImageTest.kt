package com.eignex.klause.theory.qfnra

import com.eignex.klause.arithmetic.polynomial.AlgebraicArithmetic
import com.eignex.klause.formats.smtlib.SmtLibPolynomial
import com.eignex.klause.formats.smtlib.SmtLibPolynomialProblem
import com.eignex.klause.ir.PolynomialExpression
import com.eignex.klause.ir.SourceRealId
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNull
import kotlin.test.assertTrue

class PolynomialObjectiveImageTest {
    private fun SmtLibPolynomialProblem.optimize(
        objective: PolynomialExpression,
        params: QfNraParams = QfNraParams(),
        condition: PolynomialCondition = PolynomialCondition(),
    ) = preparePolynomialObjectiveImage(formula, objective, boolCount, realCount, params, condition).finish()

    @Test
    fun `square objective should attain its global continuous minimum`() {
        val source = SmtLibPolynomial.parse("(declare-const x Real) (check-sat)")
        val objective = PolynomialExpression.Power(PolynomialExpression.Variable(SourceRealId(0)), 2)

        val result = source.optimize(objective)

        val optimum = assertIs<PolynomialObjectiveResult.Minimum>(result.result)
        assertTrue(optimum.attained)
        assertEquals(BigFraction.ZERO, optimum.value.rational)
        assertEquals(BigFraction.ZERO, optimum.assignment.realValue(0).rational)
    }

    @Test
    fun `resumed objective image should retain its exact optimum and work`() {
        val source = SmtLibPolynomial.parse("(declare-const x Real) (check-sat)")
        val objective = PolynomialExpression.Power(PolynomialExpression.Variable(SourceRealId(0)), 2)

        val resumed = preparePolynomialObjectiveImage(source.formula, objective, 0, 1).use { pending ->
            assertNull(pending.next())
            pending.finish()
        }
        val completed = source.optimize(objective)

        assertEquals(completed.stats, resumed.stats)
        val expected = assertIs<PolynomialObjectiveResult.Minimum>(completed.result)
        val actual = assertIs<PolynomialObjectiveResult.Minimum>(resumed.result)
        assertTrue(actual.attained)
        assertEquals(expected.value.rational, actual.value.rational)
    }

    @Test
    fun `strict square boundary should have an unattained infimum`() {
        val source = SmtLibPolynomial.parse("(declare-const x Real) (assert (> x 0)) (check-sat)")
        val objective = PolynomialExpression.Power(PolynomialExpression.Variable(SourceRealId(0)), 2)

        val result = source.optimize(objective)

        val optimum = assertIs<PolynomialObjectiveResult.Minimum>(result.result)
        assertFalse(optimum.attained)
        assertEquals(BigFraction.ZERO, optimum.value.rational)
    }

    @Test
    fun `a disjunctive feasible minimizer should establish attainment`() {
        val source = SmtLibPolynomial.parse(
            "(declare-const x Real) (assert (or (> x 1) (= x 0))) (check-sat)",
        )
        val objective = PolynomialExpression.Power(PolynomialExpression.Variable(SourceRealId(0)), 2)

        val result = source.optimize(objective)

        val optimum = assertIs<PolynomialObjectiveResult.Minimum>(result.result)
        assertTrue(optimum.attained)
        assertEquals(BigFraction.ZERO, optimum.value.rational)
    }

    @Test
    fun `an objective image unbounded below should establish unboundedness`() {
        val source = SmtLibPolynomial.parse("(declare-const x Real) (check-sat)")
        val objective = PolynomialExpression.Product(
            listOf(
                PolynomialExpression.Constant.of(BigFraction.MINUS_ONE.num),
                PolynomialExpression.Power(PolynomialExpression.Variable(SourceRealId(0)), 2),
            ),
        )

        val result = source.optimize(objective)

        assertIs<PolynomialObjectiveResult.Unbounded>(result.result)
    }

    @Test
    fun `empty source objective image should establish infeasibility`() {
        val source = SmtLibPolynomial.parse("(declare-const x Real) (assert (< (* x x) 0)) (check-sat)")
        val objective = PolynomialExpression.Power(PolynomialExpression.Variable(SourceRealId(0)), 2)

        val result = source.optimize(objective)

        assertIs<PolynomialObjectiveResult.Infeasible>(result.result)
    }

    @Test
    fun `irrational objective endpoint should retain exact scalar identity`() {
        val source = SmtLibPolynomial.parse(
            "(declare-const x Real) (assert (and (= (* x x) 2) (> x 0))) (check-sat)",
        )
        val objective = PolynomialExpression.Variable(SourceRealId(0))

        val result = source.optimize(objective)

        val optimum = assertIs<PolynomialObjectiveResult.Minimum>(result.result)
        assertTrue(optimum.attained)
        assertEquals(0, AlgebraicArithmetic().compare(optimum.value, optimum.assignment.realValue(0)))
    }

    @Test
    fun `conditioned optimization should not mutate the retained source scope`() {
        val source = SmtLibPolynomial.parse("(declare-const x Real) (check-sat)")
        val objective = PolynomialExpression.Power(PolynomialExpression.Variable(SourceRealId(0)), 2)
        source.optimize(objective, condition = PolynomialCondition(lower = mapOf(0 to BigFraction.ofLong(2))))

        val result = source.optimize(objective)

        val optimum = assertIs<PolynomialObjectiveResult.Minimum>(result.result)
        assertTrue(optimum.attained)
        assertEquals(BigFraction.ZERO, optimum.value.rational)
    }

    @Test
    fun `fixed source coordinates should be restored after objective projection`() {
        val source = SmtLibPolynomial.parse(
            "(declare-const x Real) (declare-const y Real) (assert (= x y)) (check-sat)",
        )
        val objective = PolynomialExpression.Power(PolynomialExpression.Variable(SourceRealId(0)), 2)
        val fixed = mapOf(1 to BigFraction.ofLong(2))

        val result = source.optimize(objective, condition = PolynomialCondition(lower = fixed, upper = fixed))

        val optimum = assertIs<PolynomialObjectiveResult.Minimum>(result.result)
        assertTrue(optimum.attained)
        assertEquals(BigFraction.ofLong(4), optimum.value.rational)
        assertEquals(BigFraction.ofLong(2), optimum.assignment.realValue(1).rational)
    }
}
