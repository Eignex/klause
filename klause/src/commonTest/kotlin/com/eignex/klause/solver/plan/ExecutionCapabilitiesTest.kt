package com.eignex.klause.solver.plan

import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.factor.global.AllDifferent
import com.eignex.klause.formats.smtlib.SmtLibPolynomial
import com.eignex.klause.formats.smtlib.realSource
import com.eignex.klause.intProblem
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem
import com.eignex.klause.openBounds
import com.eignex.klause.projection.FactorProjectionProviders
import com.eignex.klause.propagation.bake
import com.eignex.klause.realProblem
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.open.OpenTheoryResult
import com.eignex.klause.solver.open.PolynomialStrategyParams
import com.eignex.klause.solver.open.PolynomialTheoryParams
import com.eignex.klause.solver.open.pipelineRequest
import com.eignex.klause.solver.pipeline.linear.OpenTheoryPipeline
import com.eignex.klause.solver.pipeline.polynomial.execute
import com.eignex.klause.solver.pipeline.polynomial.optimize
import com.eignex.klause.theory.BuiltInEncoderProvider
import com.eignex.klause.theory.Encoder
import com.eignex.klause.theory.EncoderProvider
import com.eignex.klause.theory.EncoderSupport
import com.eignex.klause.theory.EncodingTarget
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertSame
import kotlin.test.assertTrue

class ExecutionCapabilitiesTest {
    @Test
    fun `finite counting should select complete cells independently of sampling backend`() {
        val source = intProblem(AllDifferent(intArrayOf(0, 1)), IntDomain(0, 2), IntDomain(0, 2))
        val plan = source.prepareExecutionPlan(preferFinite = true)

        val admission = plan.capabilities.admission(FiniteEngine.LOCAL_SEARCH, ExecutionOperation.EXACT_COUNT)
        val count = BacktrackSolver(source.bake()).exactCount().last()

        assertEquals(6L, count.lower)
        assertEquals(6L, count.upper)
        assertTrue(admission.runnable)
        assertEquals(listOf(ExecutionStrategy.COMPLETE), admission.arms)
        assertEquals(setOf(ExecutionClaimAuthority.PROJECTED_COUNT_BOUND), admission.claimAuthorities)
    }

    @Test
    fun `native source completion should not invent a counting surface`() {
        val source = SmtLibPolynomial.parse(
            "(declare-const x Real) (assert (= (* x x) 2))",
        ).realSource()
        val plan = source.prepareExecutionPlan()

        val admission = plan.capabilities.admission(FiniteEngine.BACKTRACK, ExecutionOperation.EXACT_COUNT)

        assertFalse(admission.runnable)
        assertEquals(ExecutionDeclineCause.OPERATION_SURFACE, admission.declines.single().cause)
        assertEquals(emptySet(), admission.claimAuthorities)
    }

    @Test
    fun `unsupported open polynomial ownership should stay distinct from exhausted arithmetic work`() {
        val source = realProblem(
            Product.real(0, 0, 0),
            Linear(intArrayOf(1), intArrayOf(0), LinearOp.GE, 0),
            intBounds = openBounds(),
            realLower = doubleArrayOf(1.0),
            realUpper = doubleArrayOf(1.0),
        )
        val supported = SmtLibPolynomial.parse(
            "(declare-const x Real) (assert (= (* x x) 2))",
        ).realSource().pipelineRequest()

        val providers = FactorProjectionProviders(encoder = EncoderProvider { factor, target ->
            if (factor is Linear && target == EncodingTarget.POLYNOMIAL) Encoder(EncoderSupport.UNSUPPORTED)
            else BuiltInEncoderProvider.select(factor, target)
        })
        val unsupported = source.prepareExecutionPlan(providers).capabilities.admission(FiniteEngine.BACKTRACK)
        val exhausted = OpenTheoryPipeline.execute(
            supported,
            PolynomialTheoryParams(maximumWork = 0),
            FiniteEngine.BACKTRACK,
        ).result

        assertFalse(unsupported.runnable)
        assertTrue(unsupported.declines.any { it.preparation == PreparedPlanDecline.OPEN_POLYNOMIAL_INTEGER })
        assertTrue(supported.preparedPlan.capabilities.admission(FiniteEngine.BACKTRACK).runnable)
        assertEquals(TerminationReason.BudgetExhausted, assertIs<OpenTheoryResult.Unknown>(exhausted).reason)
    }

    @Test
    fun `operation binding should keep immutable source ownership and direction`() {
        val source = Problem(0, 1, arrayOf(IntDomain(0, 2)), emptyArray())
        val plan = source.prepareExecutionPlan(preferFinite = true)
        val objective = LinearObjective(intCoefficients = longArrayOf(1))

        val operation = plan.withObjective(objective, maximize = true)
        val complete = operation.capabilities.admission(FiniteEngine.BACKTRACK, ExecutionOperation.OPTIMIZE)
        val heuristic = operation.capabilities.admission(FiniteEngine.LOCAL_SEARCH, ExecutionOperation.OPTIMIZE)

        assertSame(source, operation.originalSource)
        assertSame(plan.componentPlan, operation.componentPlan)
        assertSame(objective, operation.objective)
        assertTrue(operation.maximize)
        assertTrue(complete.runnable)
        assertEquals(ProcedureCompleteness.EXHAUSTIVE, complete.completeness)
        assertEquals(setOf(ExecutionClaimAuthority.WITNESS), heuristic.claimAuthorities)
    }

    @Test
    fun `affine polynomial admission should consume the installed exact objective bridge`() {
        val source = realProblem(Product.real(0, 0, 0), realLower = doubleArrayOf(0.0), realUpper = doubleArrayOf(1.0))
        val plan = source.prepareExecutionPlan(LinearObjective(realCoefficients = doubleArrayOf(1.0)))

        val satisfaction = plan.capabilities.admission(FiniteEngine.BACKTRACK)
        val optimization = plan.capabilities.admission(FiniteEngine.BACKTRACK, ExecutionOperation.OPTIMIZE)

        assertTrue(satisfaction.runnable)
        assertTrue(optimization.runnable)
        val execution = OpenTheoryPipeline.optimize(
            source.pipelineRequest(),
            LinearObjective(realCoefficients = doubleArrayOf(1.0)),
            PolynomialTheoryParams(maximumWork = 0),
            FiniteEngine.BACKTRACK,
        )
        val stopped = assertIs<com.eignex.klause.solver.result.QuadraticOptimizationResult.Unknown>(execution.result)
        assertEquals(TerminationReason.BudgetExhausted, stopped.reason)
    }

    @Test
    fun `polynomial invocation pins should not change prepared source admission or later witnesses`() {
        val source = SmtLibPolynomial.parse(
            "(declare-const x Real) (declare-const b Bool) (assert (= (* x x) 2)) (assert b)",
        ).realSource()
        val request = source.pipelineRequest()
        val scoped = PolynomialTheoryParams(
            strategy = PolynomialStrategyParams(
                assumptions = Assumptions.None.withBool(0, false),
            ),
        )

        val rejected = OpenTheoryPipeline.execute(request, scoped, FiniteEngine.BACKTRACK).result
        val fresh = OpenTheoryPipeline.execute(request, engine = FiniteEngine.BACKTRACK).result

        assertIs<OpenTheoryResult.Unsat>(rejected)
        assertTrue(assertIs<OpenTheoryResult.Sat>(fresh).assignment.boolValue(0))
        assertSame(source, request.preparedPlan.originalSource)
        assertTrue(request.preparedPlan.capabilities.admission(FiniteEngine.BACKTRACK).runnable)
    }

    @Test
    fun `mixed satisfaction portfolio arms should exclude alns`() {
        val source = Problem(0, 1, arrayOf(IntDomain(0, 2)), emptyArray())
        val plan = source.prepareExecutionPlan(LinearObjective(intCoefficients = longArrayOf(1)), preferFinite = true)

        val arms = plan.capabilities.admission(FiniteEngine.MIXED, ExecutionOperation.SATISFY)
            .portfolioArms(FiniteEngine.MIXED)

        assertEquals(listOf(ExecutionStrategy.COMPLETE, ExecutionStrategy.LOCAL_SEARCH), arms)
    }

    @Test
    fun `mixed optimization portfolio arms should keep all admitted arms`() {
        val source = Problem(0, 1, arrayOf(IntDomain(0, 2)), emptyArray())
        val plan = source.prepareExecutionPlan(LinearObjective(intCoefficients = longArrayOf(1)), preferFinite = true)

        val arms = plan.capabilities.admission(FiniteEngine.MIXED, ExecutionOperation.OPTIMIZE)
            .portfolioArms(FiniteEngine.MIXED)

        assertEquals(
            listOf(ExecutionStrategy.COMPLETE, ExecutionStrategy.LOCAL_SEARCH, ExecutionStrategy.ALNS),
            arms,
        )
    }
}
