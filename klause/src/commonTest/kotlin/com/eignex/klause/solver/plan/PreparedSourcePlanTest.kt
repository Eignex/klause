package com.eignex.klause.solver.plan

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.global.AllDifferent
import com.eignex.klause.formats.smtlib.SmtLibPolynomial
import com.eignex.klause.formats.smtlib.integerSource
import com.eignex.klause.formats.smtlib.realSource
import com.eignex.klause.intProblem
import com.eignex.klause.ir.IntBounds
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.Term
import com.eignex.klause.ir.defaultIrSemantics
import com.eignex.klause.localsearch.ScoringProjectionProvider
import com.eignex.klause.lp.bounding.withLp
import com.eignex.klause.propagation.PropagationProjectionProvider
import com.eignex.klause.propagation.bake
import com.eignex.klause.propagation.inertProviders
import com.eignex.klause.realProblem
import com.eignex.klause.realRow
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.open.pipelineRequest
import com.eignex.klause.solver.pipeline.linear.OpenSourcePreparation
import com.eignex.klause.solver.pipeline.linear.prepareOpenSource
import com.eignex.klause.solver.source.SourceProblemRoute
import com.eignex.klause.solver.source.pipelineRoute
import com.eignex.klause.theory.BuiltInEncoderProvider
import com.eignex.klause.theory.Encoder
import com.eignex.klause.theory.EncoderProvider
import com.eignex.klause.theory.EncoderSupport
import com.eignex.klause.theory.EncodingTarget
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.Bits
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertSame
import kotlin.test.assertTrue

class PreparedSourcePlanTest {
    @Test
    fun `operation binding should retain the canonical enforcing owner`() {
        val source = intProblem(Array(2) { IntDomain(0, 1) }, AllDifferent(intArrayOf(0, 1)))
        val plan = source.prepareExecutionPlan(preferFinite = true)

        val bound = plan.withObjective(LinearObjective(intCoefficients = longArrayOf(1)))

        assertSame(plan.factorOwner(0), bound.factorOwner(0))
        assertEquals(ComponentResponsibility.FINITE, bound.factorOwner(0).responsibility)
    }

    @Test
    fun `declined open polynomial composition should keep its finite source projection`() {
        val domain = IntDomain(0, 2).excludeValue(1)
        val source = Problem(
            0,
            3,
            arrayOf(domain, IntDomain(0, 2), IntDomain(0, 1)),
            arrayOf(
                Product.real(0, 0, 1),
                AllDifferent(intArrayOf(0, 1)),
                Linear(intArrayOf(1), intArrayOf(2), LinearOp.GE, 0),
            ),
            openIntHi = booleanArrayOf(false, false, true),
            numRealVars = 2,
            realLower = doubleArrayOf(-2.0, 2.0),
            realUpper = doubleArrayOf(2.0, 2.0),
        )

        val providers = FactorProjectionProviders(encoder = EncoderProvider { factor, target ->
            if (factor is Linear && target == EncodingTarget.POLYNOMIAL) Encoder(EncoderSupport.UNSUPPORTED)
            else BuiltInEncoderProvider.select(factor, target)
        })
        val plan = source.prepareExecutionPlan(providers)

        val ownership = assertNotNull(plan.componentPlan)
        val finite = ownership.cpProjection(source, ownership.cpSourceDomains(source)).problem
        assertEquals(PreparedPlanDecline.OPEN_POLYNOMIAL_INTEGER, plan.decline)
        val admission = plan.capabilities.admission(ExecutionStrategy.COMPLETE)
        assertFalse(admission.runnable)
        assertTrue(admission.declines.any { it.encoding?.factorIndex == 2 })
        assertEquals(listOf(1), plan.component(ComponentResponsibility.FINITE).factorIndices)
        assertEquals(IntVariableOwner.THEORY, ownership.intOwner(2))
        assertEquals(2, finite.numIntVars)
        assertEquals(domain, finite.intDomainOrNull(0))
        assertIs<AllDifferent>(finite.factors.single())
        assertTrue(source.intBounds.isOpenUpper(2))
    }

    @Test
    fun `finite mixed products should keep finite completion`() {
        val source = realProblem(
            Product.mixed(0, 0, 1),
            intDomains = arrayOf(IntDomain(1, 2)),
            realLower = doubleArrayOf(1.0, 4.0),
            realUpper = doubleArrayOf(4.0, 4.0),
        )

        val route = source.pipelineRoute()

        val finite = assertIs<SourceProblemRoute.Finite>(route)
        assertEquals(IntVariableOwner.CP, finite.componentPlan.intOwner(0))
        assertSame(source.factors[0], finite.problem.factors[0])
    }

    @Test
    fun `bound closure should precede polynomial admission beside finite globals`() {
        val source = Problem(
            0,
            2,
            arrayOf(IntDomain(0, 3), IntDomain(0, 3).excludeValue(1)),
            arrayOf(
                Product.real(0, 0, 0),
                Linear(intArrayOf(1), intArrayOf(0), LinearOp.LE, 2),
                AllDifferent(intArrayOf(0, 1)),
            ),
            openIntHi = booleanArrayOf(true, false),
            numRealVars = 1,
            realLower = doubleArrayOf(1.0),
            realUpper = doubleArrayOf(1.0),
        )

        val route = assertIs<SourceProblemRoute.Polynomial>(source.pipelineRoute())
        val plan = route.preparedPlan
        val finite = assertNotNull(plan.polynomialModel).finite

        assertSame(source, plan.originalSource)
        assertFalse(source.intBounds.hasUpper(0))
        assertEquals(2L, finite.intBounds.upper(0))
        assertEquals(IntDomain(0, 3).excludeValue(1), finite.intDomainOrNull(1))
        assertSame(source.factors[2], finite.factors[1])
        assertEquals(listOf(0, 1), plan.component(ComponentResponsibility.FINITE).integerCoordinates)
    }

    @Test
    fun `bounded mixed products should keep finite completion under default routing`() {
        val source = realProblem(
            Product.mixed(0, 0, 1),
            AllDifferent(intArrayOf(0, 1)),
            intDomains = arrayOf(IntDomain(0, 2), IntDomain(0, 2).excludeValue(1)),
            realLower = doubleArrayOf(1.0, 1.0),
            realUpper = doubleArrayOf(1.0, 1.0),
        )

        val route = assertIs<SourceProblemRoute.Finite>(source.pipelineRoute())
        val result = BacktrackSolver.withLp(route.problem.bake()).solve(BacktrackParams(randomSeed = 0L))

        val assignment = assertIs<com.eignex.klause.result.SolveResult.Sat>(result).assignment
        assertEquals(1L, assignment.intValue(0))
        assertEquals(FactorOwner.CP, route.componentPlan.factorOwner(1))
        assertEquals(PreparedExecutionKind.FINITE_LINEAR, route.preparedPlan.kind)
    }

    @Test
    fun `finite ownership selection should decline when the containing stop follows bound publication`() {
        val source = realProblem(
            Linear.exact(
                intArrayOf(Term.ofIntVar(0), Term.ofRealVar(0)),
                listOf(BigFraction.ONE, BigFraction.ONE), LinearOp.GE, BigFraction.ONE,
            ),
            intDomains = arrayOf(IntDomain(0, 2)),
            realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(2.0),
        )
        val objective = LinearObjective(intCoefficients = longArrayOf(1), constant = 7)
        var boundsComplete = false
        var stopObserved = false
        val stop = ExecutionControl {
            if (boundsComplete) {
                stopObserved = true
                true
            } else false
        }

        val route = assertIs<SourceProblemRoute.UnsupportedOpen>(
            source.pipelineRoute(
                objective = objective,
                maximize = true,
                boundCancellation = stop,
                onLpStats = { boundsComplete = true },
            ),
        )

        assertTrue(stopObserved)
        assertEquals(PreparedPlanDecline.RESOURCE, route.preparedPlan.decline)
        assertNull(route.preparedPlan.componentPlan)
        assertSame(source, route.preparedPlan.model)
    }

    @Test
    fun `open source preparation should keep selected deduction on its compact finite view`() {
        val open = Bits(3).also { it.set(1) }
        val row = AllDifferent(intArrayOf(0, 2))
        val source = Problem(
            0,
            intBounds = IntBounds.fromModelBounds(
                longArrayOf(1, 0, 0),
                longArrayOf(1, 0, 2),
                open,
                open,
            ),
            factors = arrayOf(row, Linear(intArrayOf(1), intArrayOf(1), LinearOp.GE, 0)),
        )
        val providers = inertProviders("The source relation is checked at a complete point.") { it === row }

        val prepared = assertIs<OpenSourcePreparation.Planned>(
            source.prepareOpenSource(
                config = com.eignex.klause.presolve.PresolveConfig.NONE,
                projections = providers.prepare(source),
            ),
        )
        val view = prepared.plan.cpProjection(prepared.model, prepared.plan.cpSourceDomains(prepared.model))

        assertEquals(IntDomain(0, 2), view.problem.rootIntDomain(1))
    }

    @Test
    fun `complete admission should not require an available scorer`() {
        val source = Problem(1, 0, emptyArray(), arrayOf(Clause(intArrayOf(0))))
        val providers = FactorProjectionProviders(scoring = ScoringProjectionProvider { null })

        val plan = source.prepareExecutionPlan(providers, preferFinite = true)

        assertTrue(plan.capabilities.admission(ExecutionStrategy.COMPLETE).runnable)
        val local = plan.capabilities.admission(ExecutionStrategy.LOCAL_SEARCH)
        assertFalse(local.runnable)
        assertEquals(ExecutionDeclineCause.HEURISTIC_PROJECTION, local.declines.single().cause)
        assertEquals(0, local.declines.single().factorIndex)
    }

    @Test
    fun `unsupported deduction should identify its source factor during admission`() {
        val source = intProblem(Linear(intArrayOf(1), intArrayOf(0), LinearOp.GE, 1), IntDomain(0, 2))
        val providers = FactorProjectionProviders(propagation = PropagationProjectionProvider { null })

        val admitted = source.prepareExecutionPlan(providers, preferFinite = true).capabilities
            .admission(ExecutionStrategy.COMPLETE)

        assertFalse(admitted.runnable)
        assertEquals(ExecutionDeclineCause.FINITE_PROJECTION, admitted.declines.single().cause)
        assertEquals(0, admitted.declines.single().factorIndex)
    }

    @Test
    fun `inert clause projection should keep exact source enumeration`() {
        val source = Problem(1, 0, emptyArray(), arrayOf(Clause(intArrayOf(0))))
        val providers = inertProviders("The original clause is checked at a complete point.")
        val plan = source.prepareExecutionPlan(providers, preferFinite = true)
        val ownership = assertNotNull(plan.componentPlan)

        val view = ownership.cpProjection(source, emptyMap()).problem
        val witnesses = BacktrackSolver(view).enumerate(BacktrackParams(randomSeed = 0L)).toList()

        assertTrue(plan.capabilities.admission(ExecutionStrategy.COMPLETE).runnable)
        assertEquals(FactorOwner.CP, ownership.factorOwner(0))
        assertEquals(listOf(true), witnesses.map { it.boolValue(0) })
    }

    @Test
    fun `objective and conditioned plans should keep selected finite deduction`() {
        val row = Linear(intArrayOf(1), intArrayOf(0), LinearOp.GE, 1)
        val source = realProblem(
            row,
            realRow(intArrayOf(0), doubleArrayOf(1.0), LinearOp.EQ, 1.0),
            intDomains = arrayOf(IntDomain(0, 2)),
            realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(2.0),
        )
        val providers = inertProviders("The source row is checked at a complete point.") { it === row }
        val sourcePlan = source.prepareExecutionPlan(providers, preferFinite = true)

        val objective = sourcePlan.withObjective(LinearObjective(intCoefficients = longArrayOf(1)))
        val conditioned = assertNotNull(objective.prepareConditionedLinearQuery())
        val view = assertNotNull(conditioned.componentPlan).cpProjection(source, mapOf(0 to IntDomain(0, 2)))

        assertSame(sourcePlan.factorProjections, objective.factorProjections)
        assertSame(sourcePlan.factorProjections, conditioned.factorProjections)
        assertEquals(IntDomain(0, 2), view.problem.rootIntDomain(0))
    }

    @Test
    fun `polynomial finite views should select by original factor identity`() {
        val row = Linear(intArrayOf(1), intArrayOf(0), LinearOp.GE, 1)
        val source = realProblem(
            Product.real(0, 0, 1),
            row,
            intDomains = arrayOf(IntDomain(0, 2)),
            realLower = doubleArrayOf(0.0, 0.0),
            realUpper = doubleArrayOf(2.0, 4.0),
        )
        val providers = inertProviders("The finite source row is checked at a complete point.") { it === row }

        val plan = source.prepareExecutionPlan(providers)
        val finite = assertNotNull(plan.polynomialModel).finite.bake(assertNotNull(plan.finiteFactorProjections))

        assertEquals(PreparedExecutionKind.POLYNOMIAL, plan.kind)
        assertEquals(IntDomain(0, 2), finite.rootIntDomain(0))
        assertEquals(setOf(1L, 2L), BacktrackSolver(finite).enumerate(BacktrackParams(randomSeed = 0L))
            .map { it.intValue(0) }.toSet())
    }

    @Test
    fun `polynomial decomposition should keep original factor indices and integer embedding`() {
        val source = realProblem(
            Product.real(0, 0, 2),
            AllDifferent(intArrayOf(0, 1)),
            Product.mixed(1, 0, 1),
            intDomains = arrayOf(IntDomain(0, 2), IntDomain(0, 2)),
            realLower = doubleArrayOf(0.0, Double.NEGATIVE_INFINITY, 2.0),
            realUpper = doubleArrayOf(Double.POSITIVE_INFINITY, Double.POSITIVE_INFINITY, 2.0),
        )

        val route = assertIs<SourceProblemRoute.Polynomial>(source.pipelineRoute())
        val plan = route.preparedPlan

        assertSame(source, plan.originalSource)
        assertSame(plan, route.request.preparedPlan)
        assertEquals(listOf(1), plan.component(ComponentResponsibility.FINITE).factorIndices)
        assertEquals(listOf(0, 2), plan.component(ComponentResponsibility.COMPLETION).factorIndices)
        assertEquals(4, plan.polynomialModel?.integerColumns?.get(1))
        assertEquals(listOf(0, 1), plan.component(ComponentResponsibility.FINITE).integerCoordinates)
        assertSame(source.factors[1], assertNotNull(plan.polynomialModel).finite.factors.single())
    }

    @Test
    fun `polynomial snapshots should keep declaration identities separate from auxiliary coordinates`() {
        val parsed = SmtLibPolynomial.parse(
            "(declare-const x Real) (declare-const b Bool) (assert (= (* (ite b x 1) x) 2))",
        )
        val source = parsed.realSource(defaultIrSemantics)

        val request = source.pipelineRequest()
        val plan = request.preparedPlan

        assertSame(source, plan.originalSource)
        assertTrue(assertNotNull(plan.model).numRealVars > plan.sourceRealCount)
        assertEquals(0, plan.realCoordinate(source.realVarNames.getValue("x")))
        assertEquals(0, plan.booleanCoordinate(source.boolVarNames.getValue("b")))
        assertFailsWith<IllegalArgumentException> { plan.realCoordinate(plan.sourceRealCount) }
    }

    @Test
    fun `conditioned linear preparation should preserve finite owners beside exact real completion`() {
        val source = realProblem(
            AllDifferent(intArrayOf(0, 1)),
            realRow(intArrayOf(0), doubleArrayOf(1.0), LinearOp.EQ, 1.0),
            intDomains = arrayOf(IntDomain(0, 2), IntDomain(0, 2)),
            realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(2.0),
        )
        val initial = source.prepareExecutionPlan(preferFinite = true)

        val prepared = assertNotNull(initial.prepareConditionedLinearQuery())
        val ownership = assertNotNull(prepared.componentPlan)

        assertSame(source, prepared.originalSource)
        assertEquals(IntVariableOwner.CP, ownership.intOwner(0))
        assertEquals(FactorOwner.CP, ownership.factorOwner(0))
        assertEquals(FactorOwner.THEORY, ownership.factorOwner(1))
        assertEquals(ProblemPipeline.EXACT_LIRA, ownership.theoryPipeline)
    }

    @Test
    fun `nonlinear source declarations should keep interleaved exact numeric coordinates`() {
        val source = SmtLibPolynomial.parse(
            "(declare-const x Int) (declare-const r Real) (declare-const z Int) (assert (= (* x z) r))",
        ).integerSource()

        val plan = source.prepareExecutionPlan()

        assertSame(source, plan.originalSource)
        assertEquals(PreparedExecutionKind.NONLINEAR_INTEGER, plan.kind)
        kotlin.test.assertNull(plan.model)
        assertEquals(0, plan.integerCoordinate(0))
        assertEquals(2, plan.integerCoordinate(1))
        assertEquals(1, plan.realCoordinate(0))
    }

    private fun PreparedSourcePlan.component(responsibility: ComponentResponsibility) =
        components.single { it.responsibility == responsibility }
}
