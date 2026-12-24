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
    @Test
    fun `a complete source point should be checked without isolating its roots again`() {
        val x = PolynomialExpression.Variable(SourceRealId(0))
        val zero = PolynomialExpression.Constant.of(BigFraction.ZERO.num)
        val source = PolynomialRealProblem(PolynomialRealFormula.Atom(x, PolynomialRelation.GT, zero),
            1, 0, 1, 0, mapOf("x" to 0), emptyMap())
        val root = AlgebraicArithmetic().roots(RationalPolynomial.of(-2, 0, 1)).last()
        val point = Sample(booleanArrayOf(), longArrayOf(), doubleArrayOf(1.5), algebraicReals = listOf(root))
        val limits = PolynomialLimits(maxDenseCoefficients = 1, maxMatrixCells = 0)

        val checked = prepareProjectedPolynomialWitness(source, point, ExecutionControl.Never, limits).finish()

        assertIs<SourceEvidenceCheck.Checked>(checked)
    }

    @Test
    fun `resumed source checking should spend the same work as uninterrupted checking`() {
        val x = PolynomialExpression.Variable(SourceRealId(0))
        val formula = PolynomialRealFormula.And(List(65) { index ->
            PolynomialRealFormula.Atom(x, PolynomialRelation.GT,
                PolynomialExpression.Constant.of(BigFraction.ofLong(-index.toLong()).num))
        })
        val source = PolynomialRealProblem(formula, 1, 0, 1, 0, mapOf("x" to 0), emptyMap())
        val root = AlgebraicArithmetic().roots(RationalPolynomial.of(-2, 0, 1)).last()
        val point = Sample(booleanArrayOf(), longArrayOf(), doubleArrayOf(1.5), algebraicReals = listOf(root))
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
        val x = PolynomialExpression.Variable(SourceRealId(0))
        val auxiliary = PolynomialExpression.Variable(SourceRealId(1))
        val formula = PolynomialRealFormula.Atom(
            PolynomialExpression.Power(auxiliary, 2),
            PolynomialRelation.EQ,
            x,
        )
        val source = PolynomialRealProblem(formula, 2, 0, 1, 0, mapOf("x" to 0), emptyMap())
        val point = Sample(
            booleanArrayOf(),
            longArrayOf(),
            doubleArrayOf(2.0),
            exactReals = listOf(BigFraction.ofLong(2)),
        )

        val checked = prepareProjectedPolynomialWitness(source, point, ExecutionControl.Never, PolynomialLimits())
            .use { pending ->
                assertNull(pending.next())
                pending.finish()
            }

        assertIs<SourceEvidenceCheck.Checked>(checked)
    }

    @Test
    fun `projected algebraic point should admit its lowering extension`() {
        val x = PolynomialExpression.Variable(SourceRealId(0))
        val auxiliary = PolynomialExpression.Variable(SourceRealId(1))
        val formula = PolynomialRealFormula.Atom(
            auxiliary,
            PolynomialRelation.EQ,
            PolynomialExpression.Power(x, 2),
        )
        val source = PolynomialRealProblem(formula, 2, 0, 1, 0, mapOf("x" to 0), emptyMap())
        val root = AlgebraicArithmetic().roots(
            RationalPolynomial(
                listOf(BigFraction.ofLong(-2), BigFraction.ZERO, BigFraction.ONE),
            ),
        ).last()
        val point = Sample(booleanArrayOf(), longArrayOf(), doubleArrayOf(1.5), algebraicReals = listOf(root))

        val checked = prepareProjectedPolynomialWitness(source, point, ExecutionControl.Never, PolynomialLimits())
            .finish()

        assertIs<SourceEvidenceCheck.Checked>(checked)
    }

    @Test
    fun `another root of the same polynomial should not replace the source point`() {
        val x = PolynomialExpression.Variable(SourceRealId(0))
        val zero = PolynomialExpression.Constant.of(BigFraction.ZERO.num)
        val source = PolynomialRealProblem(
            PolynomialRealFormula.Atom(x, PolynomialRelation.GT, zero),
            1,
            0,
            1,
            0,
            mapOf("x" to 0),
            emptyMap(),
        )
        val root = AlgebraicArithmetic().roots(
            RationalPolynomial(
                listOf(BigFraction.ofLong(-2), BigFraction.ZERO, BigFraction.ONE),
            ),
        ).first()
        val point = Sample(booleanArrayOf(), longArrayOf(), doubleArrayOf(-1.5), algebraicReals = listOf(root))

        val checked = prepareProjectedPolynomialWitness(source, point, ExecutionControl.Never, PolynomialLimits())
            .finish()

        assertIs<SourceEvidenceCheck.Rejected>(checked)
    }

    @Test
    fun `source point without a real lowering extension should be rejected`() {
        val x = PolynomialExpression.Variable(SourceRealId(0))
        val auxiliary = PolynomialExpression.Variable(SourceRealId(1))
        val source = PolynomialRealProblem(
            PolynomialRealFormula.Atom(
                PolynomialExpression.Power(auxiliary, 2),
                PolynomialRelation.EQ,
                x,
            ),
            2,
            0,
            1,
            0,
            mapOf("x" to 0),
            emptyMap(),
        )
        val point = Sample(
            booleanArrayOf(),
            longArrayOf(),
            doubleArrayOf(-1.0),
            exactReals = listOf(BigFraction.MINUS_ONE),
        )

        val checked = prepareProjectedPolynomialWitness(source, point, ExecutionControl.Never, PolynomialLimits())
            .finish()

        assertIs<SourceEvidenceCheck.Rejected>(checked)
    }

    @Test
    fun `lowering Boolean auxiliaries should stay existential`() {
        val auxiliary = PolynomialRealFormula.BooleanVariable(SourceBoolId(0))
        val source = PolynomialRealProblem(auxiliary, 0, 1, 0, 0, emptyMap(), emptyMap())
        val point = Sample(booleanArrayOf(), longArrayOf())

        val checked = prepareProjectedPolynomialWitness(source, point, ExecutionControl.Never, PolynomialLimits())
            .finish()

        assertIs<SourceEvidenceCheck.Checked>(checked)
    }

    @Test
    fun `extension should not change original Boolean coordinates`() {
        val variable = PolynomialRealFormula.BooleanVariable(SourceBoolId(0))
        val source = PolynomialRealProblem(variable, 0, 1, 0, 1, emptyMap(), mapOf("b" to 0))
        val point = Sample(booleanArrayOf(false), longArrayOf())

        val checked = prepareProjectedPolynomialWitness(source, point, ExecutionControl.Never, PolynomialLimits())
            .finish()

        assertIs<SourceEvidenceCheck.Rejected>(checked)
    }

    @Test
    fun `approximate source coordinates should withhold exact checking`() {
        val source = PolynomialRealProblem(
            PolynomialRealFormula.Constant(true),
            1,
            0,
            1,
            0,
            mapOf("x" to 0),
            emptyMap(),
        )
        val point = Sample(booleanArrayOf(), longArrayOf(), doubleArrayOf(1.0))

        val checked = prepareProjectedPolynomialWitness(source, point, ExecutionControl.Never, PolynomialLimits())
            .finish()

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
        val x = PolynomialExpression.Variable(SourceRealId(0))
        val auxiliary = PolynomialExpression.Variable(SourceRealId(1))
        val source = PolynomialRealProblem(
            PolynomialRealFormula.Atom(
                PolynomialExpression.Power(auxiliary, 2),
                PolynomialRelation.EQ,
                x,
            ),
            2,
            0,
            1,
            0,
            mapOf("x" to 0),
            emptyMap(),
        )
        val point = Sample(
            booleanArrayOf(),
            longArrayOf(),
            doubleArrayOf(2.0),
            exactReals = listOf(BigFraction.ofLong(2)),
        )

        val checked = prepareProjectedPolynomialWitness(source, point, cancellation, PolynomialLimits()).finish()

        assertIs<SourceEvidenceCheck.Unavailable>(checked)
        assertTrue(spent >= 4L)
    }
}
