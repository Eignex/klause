package com.eignex.klause.solver.pipeline.finite

import com.eignex.klause.engine.PortfolioLifecycleKind
import com.eignex.klause.evidence.SourceCondition
import com.eignex.klause.evidence.SourceCoordinate
import com.eignex.klause.evidence.SourceProofContext
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.formats.mps.Mps
import com.eignex.klause.formats.mps.toLinearSourceProblem
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.portfolio.EngineMix
import com.eignex.klause.portfolio.Kind
import com.eignex.klause.portfolio.PortfolioInvocationResources
import com.eignex.klause.portfolio.PortfolioScenario
import com.eignex.klause.propagation.bake
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.neighborhood.minimizedSource
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.open.TheoryParams
import com.eignex.klause.solver.pipeline.linear.OpenTheoryPipeline
import com.eignex.klause.solver.pipeline.linear.optimizeLinear
import com.eignex.klause.solver.plan.ExecutionOperation
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.plan.prepareExecutionPlan
import com.eignex.klause.solver.source.SourceAttachment
import com.eignex.klause.solver.source.autoArms
import com.eignex.klause.solver.source.prepareSource
import com.eignex.klause.solver.source.requestsFiniteNumericalCompanions
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertSame
import kotlin.test.assertTrue
import kotlin.time.Duration.Companion.microseconds
import kotlin.time.TestTimeSource

class FiniteNumericalCompanionsTest {
    private val integerCost = LinearObjective(intCoefficients = longArrayOf(1))
    private val ordinary = PortfolioScenario.sequential(Kind.COP)

    private fun withUnitReal(vararg domains: IntDomain, bools: Int = 0, factors: Array<Factor> = emptyArray()) =
        Problem(bools, domains.size, arrayOf(*domains), factors, numRealVars = 1,
            realLower = doubleArrayOf(0.0), realUpper = doubleArrayOf(1.0)).bake()

    private inner class CompanionSetup(count: Int, private val params: TheoryParams, vararg rows: Linear) {
        private val model = Problem(0, count, Array(count) { IntDomain(0, 1) }, arrayOf(*rows), numRealVars = 1,
            realLower = doubleArrayOf(0.0), realUpper = doubleArrayOf(0.0)).bake()
        private val objective = LinearObjective(intCoefficients = LongArray(count) { 1L })
        private val cost = finiteNumericalCompanionEligibility(model, ordinary, objective, params)
            .requirements.construction
        val plan = model.prepareExecutionPlan(objective, preferFinite = true)

        fun companions(): FiniteNumericalCompanions =
            assertNotNull(FiniteNumericalCompanions.prepare(model, objective, params, ExecutionControl.Never, cost)
                .companions)
    }

    @Test
    fun `an integer MPS tolerance envelope taken without a request should seat no companions`() {
        val source = assertNotNull(Mps.parse(
            "ROWS\n N COST\n E BALANCE\nCOLUMNS\n M0 'MARKER' 'INTORG'\n" +
                " X COST 1 BALANCE 1\n Y BALANCE -0.2\n M1 'MARKER' 'INTEND'\n" +
                "BOUNDS\n UP B X 1\n UP B Y 5\nENDATA\n",
        ).toLinearSourceProblem())

        val invocation = prepareSource(
            SourceAttachment(source, ProblemSettings()), ExecutionOperation.OPTIMIZE, FiniteEngine.MIXED,
        )

        assertFalse(invocation.requestsFiniteNumericalCompanions)
    }

    @Test
    fun `point delivery should control imported seeds for both companions`() {
        val setup = CompanionSetup(4, TheoryParams(maxFlips = 1),
            Linear(intArrayOf(1, 1, 1, 1), intArrayOf(0, 1, 2, 3), LinearOp.GE, 0))
        val center = Sample(BooleanArray(0), LongArray(4) { 1 }, doubleArrayOf(0.0),
            exactReals = listOf(BigFraction.ZERO))

        for (sharePoints in listOf(false, true)) {
            for (arm in 0..1) {
                val events = mutableListOf<PortfolioLifecycleKind>()
                val companions = setup.companions()
                companions.incumbents.exchange.offer(center, BigFraction.ofLong(4))

                PortfolioInvocationResources(2, 1, 0, ExecutionControl.Never, null).use { resources ->
                    companions.factories(setup.plan, 0, sharePoints).elementAt(arm)
                        .materialize(setup.plan, resources.slots[arm]).use { worker ->
                            worker.onLifecycle = { kind, _ -> events += kind }
                            assertNotNull(worker.newResumableSearch(companions.incumbents::bound)).use { search ->
                                repeat(4) {
                                    if (!search.isDone) search.runSlice(ExecutionControl.Never, 1_000, 5_000) { }
                                }
                            }
                        }
                }

                assertEquals(sharePoints, PortfolioLifecycleKind.INCUMBENT_IMPORTED in events)
                if (!sharePoints) {
                    assertFalse(PortfolioLifecycleKind.INCUMBENT_READ in events)
                    assertFalse(PortfolioLifecycleKind.INCUMBENT_CONSUMED in events)
                }
                assertEquals(4.0, companions.incumbents.bound())
                assertSame(center, companions.incumbents.exchange.current()?.assignment)
            }
        }
    }

    @Test
    fun `a paused numerical companion should retain its global bound after retirement`() {
        val setup = CompanionSetup(3, TheoryParams(),
            Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.GE, 1),
            Linear(intArrayOf(1, 1), intArrayOf(1, 2), LinearOp.GE, 1),
            Linear(intArrayOf(1, 1), intArrayOf(0, 2), LinearOp.GE, 1))
        val companions = setup.companions()

        PortfolioInvocationResources(2, 1, 0, ExecutionControl.Never, null).use { resources ->
            companions.factories(setup.plan, 0).first().materialize(setup.plan, resources.slots[0]).use { worker ->
                val search = assertNotNull(worker.newResumableSearch { Double.POSITIVE_INFINITY })
                search.use {
                    repeat(32) {
                        if (companions.objectiveBound == null) search.runSlice(ExecutionControl.Never, 1_000, 1) { }
                    }
                    assertFalse(search.isDone)
                    assertNotNull(companions.objectiveBound)
                }
                val retained = assertNotNull(companions.objectiveBound)
                search.close()
                assertSame(retained, companions.objectiveBound)
            }
        }
    }

    @Test
    fun `preparation should time ready and cancelled affine captures`() {
        for (ready in listOf(false, true)) {
            val model = withUnitReal(IntDomain(0, 1))
            val cost = finiteNumericalCompanionEligibility(model, ordinary,
                integerCost, TheoryParams()).requirements.construction
            val clock = TestTimeSource()
            val cancellation = ExecutionControl {
                clock += 1.microseconds
                !ready
            }

            val prepared = FiniteNumericalCompanions.prepare(model, integerCost, TheoryParams(), cancellation, cost,
                clock = clock)

            assertEquals(ready, prepared.companions != null)
            assertTrue(prepared.elapsedNanos >= 1_000)
        }
    }

    @Test
    fun `numerical admission should retain explicit finite recipes and pure integer coverage`() {
        val binary = withUnitReal(IntDomain(0, 1))
        val integers = Problem(0, 1, arrayOf(IntDomain(0, 1)), emptyArray()).bake()
        val general = withUnitReal(IntDomain(0, 2))
        val cases = listOf(
            Triple(binary, ordinary, true),
            Triple(integers, ordinary, false),
            Triple(general, ordinary, false),
            Triple(binary, ordinary.copy(arms = 1), false),
            Triple(binary, ordinary.copy(explicitArms = true), false),
            Triple(binary, ordinary.copy(arms = PortfolioScenario.DEFAULT_ARMS + 1), false),
            Triple(binary, ordinary.copy(cores = 2, arms = autoArms(2)), true),
            Triple(binary, ordinary.copy(cores = 4, arms = autoArms(4)), true),
            Triple(binary, ordinary.copy(cores = 8, arms = autoArms(8)), true),
            Triple(binary, ordinary.copy(cores = 2, arms = 2), false),
            Triple(binary, ordinary.copy(kind = Kind.CSP), false),
            Triple(binary, ordinary.copy(engine = EngineMix.BACKTRACK), false),
            Triple(binary, ordinary.copy(btEdit = { it }), false),
        )

        for ((model, scenario, admitted) in cases) {
            assertEquals(admitted, finiteNumericalCompanionEligibility(model, scenario,
                integerCost, TheoryParams()).admitted)
        }
    }

    @Test
    fun `a checked numerical optimum should complete the same finite working model`() {
        val model = Problem(0, 1, arrayOf(IntDomain(0, 1)), emptyArray())
        val context = model.minimizedSource(integerCost)
        val result = OpenTheoryPipeline.optimizeLinear(context)

        val completed = finiteNumericalCompletion(result, context, ExecutionControl.Never)

        assertEquals(0.0, assertIs<MinimizeResult.Optimal>(completed).objective)
    }

    @Test
    fun `a restricted numerical proof should not finish its weaker finite invocation`() {
        val model = Problem(0, 1, arrayOf(IntDomain(0, 1)), emptyArray())
        val context = model.minimizedSource(integerCost)
        val restricted = SourceProofContext(context.scope.copy(condition = SourceCondition(
            lower = mapOf(SourceCoordinate(SourceCoordinate.Kind.Integer, 0) to BigFraction.ONE))),
            context.coordinates, context.premises, context.objective, context.objectiveConstant)
        val result = OpenTheoryPipeline.optimizeLinear(restricted)

        val completed = finiteNumericalCompletion(result, context, ExecutionControl.Never)

        assertIs<MinimizeResult.BestFound>(completed)
    }
}
