package com.eignex.klause.solver.pipeline

import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.formats.smtlib.SmtLibPolynomial
import com.eignex.klause.formats.smtlib.realSource
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.NonlinearIntegerProblem
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.PolynomialRealFormula
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.QuadraticObjectiveSpec
import com.eignex.klause.ir.QuadraticObjectiveTerm
import com.eignex.klause.ir.QuadraticVariable
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SourceRealId
import com.eignex.klause.ir.TranscendentalFormula
import com.eignex.klause.ir.TranscendentalProblem
import com.eignex.klause.realProblem
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.plan.ExecutionClaimAuthority
import com.eignex.klause.solver.plan.ExecutionDeclineCause
import com.eignex.klause.solver.plan.ExecutionOperation
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.plan.PreparedExecutionKind
import com.eignex.klause.solver.plan.PreparedPlanDecline
import com.eignex.klause.solver.plan.admission
import com.eignex.klause.solver.plan.prepareExecutionPlan
import com.eignex.klause.solver.plan.preparePolynomialExecutionPlan
import com.eignex.klause.solver.plan.prepareTranscendentalExecutionPlan
import com.eignex.klause.theory.wrappedEncoders
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertSame
import kotlin.test.assertTrue

class PreparedSourcePlanObjectiveBindingTest {
    @Test
    fun `objective binding should keep completed polynomial encoders after their construction scope ends`() {
        val source = realProblem(
            Product.real(0, 0, 1),
            intDomains = arrayOf(IntDomain(0, 2)),
            realLower = doubleArrayOf(0.0, 0.0),
            realUpper = doubleArrayOf(2.0, 4.0),
        )
        var installations = 0
        var stopped = false
        val providers = wrappedEncoders(
            { _, _, selected -> selected.enforcesSource },
            support = { it.support },
        ) { selected, view, encoding ->
            installations++
            selected.install(view, encoding)
        }
        val plan = source.prepareExecutionPlan(providers, cancellation = ExecutionControl { stopped })
        val preparedInstallations = installations
        val objective = LinearObjective(intCoefficients = longArrayOf(1), constant = 7)
        stopped = true

        val operation = plan.withObjective(objective, maximize = true)
        val admission = operation.capabilities.admission(FiniteEngine.BACKTRACK, ExecutionOperation.OPTIMIZE)

        assertTrue(preparedInstallations > 0)
        assertEquals(preparedInstallations, installations)
        assertTrue(admission.runnable)
        assertSame(plan.finiteFactorProjections, operation.finiteFactorProjections)
        assertSame(plan.factorProjections, operation.factorProjections)
        assertSame(source, operation.originalSource)
        assertSame(objective, operation.objective)
        assertTrue(operation.maximize)
        assertEquals(plan.polynomialIntegerCoordinate(0), operation.polynomialIntegerCoordinate(0))
        assertNull(plan.objective)
    }

    @Test
    fun `invalid objective coordinates should preserve polynomial satisfaction and allow a rebind`() {
        val source = SmtLibPolynomial.parse(
            "(declare-const x Real) (assert (= (* x x) 2))",
        ).realSource()
        val plan = source.prepareExecutionPlan()
        val invalid = plan.withObjective(LinearObjective(realCoefficients = doubleArrayOf(1.0, 1.0)))
        val objective = LinearObjective(realCoefficients = doubleArrayOf(0.5), constant = 7)

        val rebound = invalid.withObjective(objective, maximize = true)

        assertTrue(invalid.capabilities.admission(FiniteEngine.BACKTRACK).runnable)
        assertEquals(
            ExecutionDeclineCause.OBJECTIVE,
            invalid.capabilities.admission(FiniteEngine.BACKTRACK, ExecutionOperation.OPTIMIZE).declines.single().cause,
        )
        assertTrue(rebound.capabilities.admission(FiniteEngine.BACKTRACK, ExecutionOperation.OPTIMIZE).runnable)
        assertEquals(
            setOf(ExecutionClaimAuthority.WITNESS),
            rebound.capabilities.admission(FiniteEngine.LOCAL_SEARCH, ExecutionOperation.OPTIMIZE).claimAuthorities,
        )
        assertSame(source, rebound.originalSource)
        assertSame(objective, rebound.objective)
        assertTrue(rebound.maximize)
        assertEquals(plan.realCoordinate(0), rebound.realCoordinate(0))
    }

    @Test
    fun `objective binding should not repair interrupted structural preparation`() {
        val source = Problem(0, 1, arrayOf(IntDomain(0, 2)), emptyArray())
        val plan = source.prepareExecutionPlan(cancellation = ExecutionControl { true })

        val operation = plan.withObjective(LinearObjective(intCoefficients = longArrayOf(1)))
        val admission = operation.capabilities.admission(FiniteEngine.BACKTRACK)

        assertEquals(PreparedPlanDecline.RESOURCE, operation.decline)
        assertEquals(PreparedExecutionKind.DECLINED, operation.kind)
        assertFalse(admission.runnable)
        assertTrue(admission.declines.any { it.preparation == PreparedPlanDecline.RESOURCE })
        assertSame(source, operation.originalSource)
    }

    @Test
    fun `quadratic rebinding should keep exact source units but drop an earlier affine objective`() {
        val source = SmtLibPolynomial.parse(
            "(declare-const x Real) (assert (= (* x x) 2))",
        ).realSource()
        val affine = source.prepareExecutionPlan().withObjective(
            LinearObjective(realCoefficients = doubleArrayOf(0.5)),
            maximize = true,
        )
        val coefficient = SemanticRational.of(
            com.eignex.util.numbers.bigIntOf(1),
            com.eignex.util.numbers.bigIntOf(3),
        )
        val objective = QuadraticObjectiveSpec(
            listOf(
                QuadraticObjectiveTerm(
                    coefficient,
                    QuadraticVariable.Real(SourceRealId(0)),
                    QuadraticVariable.Real(SourceRealId(0)),
                ),
            ),
        )

        val operation = affine.withObjective(objective, ObjectiveSense.MAXIMIZE)

        assertSame(objective, operation.quadraticObjective)
        assertEquals(coefficient, operation.quadraticObjective?.terms?.single()?.coefficient)
        assertEquals(ObjectiveSense.MAXIMIZE, operation.quadraticSense)
        assertNull(operation.objective)
        assertSame(source, operation.originalSource)
        assertTrue(operation.capabilities.admission(FiniteEngine.BACKTRACK, ExecutionOperation.OPTIMIZE).runnable)
        assertTrue(affine.maximize)
    }

    @Test
    fun `native integer objective binding should preserve interleaved numeric declarations without finite domains`() {
        val source = NonlinearIntegerProblem(
            PolynomialRealFormula.Constant(true),
            3,
            0,
            mapOf("n" to 1),
            mapOf("x" to 0, "y" to 2),
            emptyMap(),
        )
        val plan = source.prepareExecutionPlan()
        val objective = QuadraticObjectiveSpec(emptyList())

        val operation = plan.withObjective(objective, ObjectiveSense.MAXIMIZE)

        assertSame(source, operation.originalSource)
        assertNull(operation.model)
        assertNull(operation.finiteIntegerCoordinate(0))
        assertEquals(1, operation.integerCoordinate(0))
        assertEquals(0, operation.realCoordinate(0))
        assertEquals(2, operation.realCoordinate(1))
        assertEquals(PreparedExecutionKind.NONLINEAR_INTEGER, operation.kind)
        assertTrue(operation.capabilities.admission(FiniteEngine.BACKTRACK, ExecutionOperation.OPTIMIZE).runnable)
        assertFalse(operation.capabilities.admission(FiniteEngine.BACKTRACK, ExecutionOperation.EXACT_COUNT).runnable)
    }

    @Test
    fun `transcendental binding should admit traversal optimization in source coordinates`() {
        val source = TranscendentalProblem(
            TranscendentalFormula.Constant(true),
            mapOf("n" to 1),
            mapOf("x" to 0),
            emptyMap(),
        )
        val plan = source.prepareTranscendentalExecutionPlan()

        val operation = plan.withObjective(LinearObjective(intCoefficients = longArrayOf(1)), maximize = true)
        val admission = operation.capabilities.admission(FiniteEngine.BACKTRACK, ExecutionOperation.OPTIMIZE)

        assertSame(source, operation.originalSource)
        assertNull(operation.model)
        assertNull(operation.finiteIntegerCoordinate(0))
        assertEquals(1, operation.integerCoordinate(0))
        assertEquals(0, operation.realCoordinate(0))
        assertEquals(PreparedExecutionKind.TRANSCENDENTAL, operation.kind)
        assertTrue(operation.capabilities.admission(FiniteEngine.BACKTRACK).runnable)
        assertTrue(admission.runnable)
        assertEquals(
            setOf(
                ExecutionClaimAuthority.WITNESS,
                ExecutionClaimAuthority.REFUTATION,
                ExecutionClaimAuthority.OPTIMALITY,
            ),
            admission.claimAuthorities,
        )
    }

    @Test
    fun `final preparation stop should keep completed polynomial coordinates across objective binding`() {
        val source = realProblem(
            Product.mixed(0, 0, 1),
            intDomains = arrayOf(IntDomain(1, 2)),
            realLower = doubleArrayOf(1.0, 4.0),
            realUpper = doubleArrayOf(4.0, 4.0),
        )
        var polls = 0
        val complete = source.preparePolynomialExecutionPlan(
            cancellation = ExecutionControl {
                polls++
                false
            },
        )
        val lastPoll = polls
        polls = 0
        val stopped = source.preparePolynomialExecutionPlan(cancellation = ExecutionControl { ++polls >= lastPoll })

        val operation = stopped.withObjective(LinearObjective(intCoefficients = longArrayOf(1)))

        assertEquals(PreparedPlanDecline.RESOURCE, operation.decline)
        assertEquals(PreparedExecutionKind.DECLINED, operation.kind)
        assertEquals(assertNotNull(complete.polynomialIntegerCoordinate(0)), operation.polynomialIntegerCoordinate(0))
        assertEquals(0, operation.finiteIntegerCoordinate(0))
        assertSame(stopped.polynomialModel, operation.polynomialModel)
        assertSame(stopped.finiteFactorProjections, operation.finiteFactorProjections)
        assertEquals(0, assertNotNull(operation.finiteFactorProjections).problem.numFactors)
    }
}
