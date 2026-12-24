package com.eignex.klause.solver.pipeline

import com.eignex.klause.arithmetic.polynomial.AlgebraicArithmetic
import com.eignex.klause.arithmetic.polynomial.PolynomialLimits
import com.eignex.klause.evidence.SourceEvidenceCheck
import com.eignex.klause.ir.PolynomialExpression
import com.eignex.klause.ir.PolynomialRealFormula
import com.eignex.klause.ir.PolynomialRealProblem
import com.eignex.klause.ir.PolynomialRelation
import com.eignex.klause.ir.SourceBoolId
import com.eignex.klause.ir.SourceRealId
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.pipeline.polynomial.prepareProjectedPolynomialWitness
import com.eignex.klause.util.AlgebraicReal
import com.eignex.klause.util.ArithmeticBudget
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.RationalPolynomial
import com.eignex.klause.util.WorkMeter
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNull
import kotlin.test.assertTrue

class ProjectedPolynomialWitnessTest {
    private val x = PolynomialExpression.Variable(SourceRealId(0))
    private val auxiliary = PolynomialExpression.Variable(SourceRealId(1))
    private val zero = PolynomialExpression.Constant.of(BigFraction.ZERO.num)
    private val auxiliarySquareIsX =
        PolynomialRealFormula.Atom(PolynomialExpression.Power(auxiliary, 2), PolynomialRelation.EQ, x)

    @Test
    fun `a complete source point should be checked without isolating its roots again`() {
        val source = projectedSource(PolynomialRealFormula.Atom(x, PolynomialRelation.GT, zero))
        val point = algebraicPoint(1.5, squareRootsOfTwo().last())
        val limits = PolynomialLimits(maxDenseCoefficients = 1, maxMatrixCells = 0)

        val checked = prepareProjectedPolynomialWitness(source, point, ExecutionControl.Never, limits).finish()

        assertIs<SourceEvidenceCheck.Checked>(checked)
    }

    @Test
    fun `resumed source checking should spend the same work as uninterrupted checking`() {
        val formula = PolynomialRealFormula.And(List(65) { index ->
            PolynomialRealFormula.Atom(x, PolynomialRelation.GT,
                PolynomialExpression.Constant.of(BigFraction.ofLong(-index.toLong()).num))
        })
        val source = projectedSource(formula)
        val point = algebraicPoint(1.5, squareRootsOfTwo().last())
        val resumedBudget = ArithmeticBudget(ExecutionControl.Never, 100_000)
        val uninterruptedBudget = ArithmeticBudget(ExecutionControl.Never, 100_000)

        val pending = prepareProjectedPolynomialWitness(source, point, resumedBudget, PolynomialLimits())
        assertNull(pending.next())
        val resumed = pending.finish()
        val uninterrupted = prepareProjectedPolynomialWitness(source, point, uninterruptedBudget, PolynomialLimits())
            .finish()

        assertEquals(uninterruptedBudget.spent, resumedBudget.spent)
        assertEquals(SourceEvidenceCheck.Checked, resumed)
        assertEquals(uninterrupted, resumed)
    }

    @Test
    fun `projected rational point should admit an irrational lowering auxiliary`() {
        val source = projectedSource(auxiliarySquareIsX, realColumns = 2)
        val point = rationalPoint(2)

        val checked = prepareProjectedPolynomialWitness(source, point, ExecutionControl.Never, PolynomialLimits())
            .use { pending ->
                assertNull(pending.next())
                pending.finish()
            }

        assertIs<SourceEvidenceCheck.Checked>(checked)
    }

    @Test
    fun `projected algebraic point should admit its lowering extension`() {
        val formula = PolynomialRealFormula.Atom(
            auxiliary,
            PolynomialRelation.EQ,
            PolynomialExpression.Power(x, 2),
        )
        val source = projectedSource(formula, realColumns = 2)
        val point = algebraicPoint(1.5, squareRootsOfTwo().last())

        val checked = checkProjected(source, point)

        assertIs<SourceEvidenceCheck.Checked>(checked)
    }

    @Test
    fun `another root of the same polynomial should not replace the source point`() {
        val source = projectedSource(PolynomialRealFormula.Atom(x, PolynomialRelation.GT, zero))
        val point = algebraicPoint(-1.5, squareRootsOfTwo().first())

        val checked = checkProjected(source, point)

        assertIs<SourceEvidenceCheck.Rejected>(checked)
    }

    @Test
    fun `source point without a real lowering extension should be rejected`() {
        val source = projectedSource(auxiliarySquareIsX, realColumns = 2)
        val point = rationalPoint(-1)

        val checked = checkProjected(source, point)

        assertIs<SourceEvidenceCheck.Rejected>(checked)
    }

    @Test
    fun `lowering Boolean auxiliaries should stay existential`() {
        val auxiliary = PolynomialRealFormula.BooleanVariable(SourceBoolId(0))
        val source = PolynomialRealProblem(auxiliary, 0, 1, 0, 0, emptyMap(), emptyMap())
        val point = Sample(booleanArrayOf(), longArrayOf())

        val checked = checkProjected(source, point)

        assertIs<SourceEvidenceCheck.Checked>(checked)
    }

    @Test
    fun `extension should not change original Boolean coordinates`() {
        val variable = PolynomialRealFormula.BooleanVariable(SourceBoolId(0))
        val source = PolynomialRealProblem(variable, 0, 1, 0, 1, emptyMap(), mapOf("b" to 0))
        val point = Sample(booleanArrayOf(false), longArrayOf())

        val checked = checkProjected(source, point)

        assertIs<SourceEvidenceCheck.Rejected>(checked)
    }

    @Test
    fun `approximate source coordinates should withhold exact checking`() {
        val source = projectedSource(PolynomialRealFormula.Constant(true))
        val point = Sample(booleanArrayOf(), longArrayOf(), doubleArrayOf(1.0))

        val checked = checkProjected(source, point)

        assertIs<SourceEvidenceCheck.Unavailable>(checked)
    }

    @Test
    fun `checking should charge the containing work allowance without renewing it`() {
        var spent = 0L
        val cancellation = object : ExecutionControl() {
            override fun isCancelled(): Boolean = spent >= 4L
            override val accounting = WorkMeter { units ->
                spent += units
            }
        }
        val source = projectedSource(auxiliarySquareIsX, realColumns = 2)
        val point = rationalPoint(2)

        val checked = prepareProjectedPolynomialWitness(source, point, cancellation, PolynomialLimits()).finish()

        assertIs<SourceEvidenceCheck.Unavailable>(checked)
        assertTrue(spent >= 4L)
    }

    // Column 0 is the source column x; every further real column is an auxiliary of the lowering.
    private fun projectedSource(formula: PolynomialRealFormula, realColumns: Int = 1) =
        PolynomialRealProblem(formula, realColumns, 0, 1, 0, mapOf("x" to 0), emptyMap())

    private fun squareRootsOfTwo() = AlgebraicArithmetic().roots(RationalPolynomial.of(-2, 0, 1))

    private fun algebraicPoint(approximation: Double, exact: AlgebraicReal) =
        Sample(booleanArrayOf(), longArrayOf(), doubleArrayOf(approximation), algebraicReals = listOf(exact))

    private fun rationalPoint(value: Long) = Sample(
        booleanArrayOf(),
        longArrayOf(),
        doubleArrayOf(value.toDouble()),
        exactReals = listOf(BigFraction.ofLong(value)),
    )

    private fun checkProjected(source: PolynomialRealProblem, point: Sample) =
        prepareProjectedPolynomialWitness(source, point, ExecutionControl.Never, PolynomialLimits()).finish()
}
