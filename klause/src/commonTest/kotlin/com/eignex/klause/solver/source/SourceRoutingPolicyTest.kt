package com.eignex.klause.solver.source

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.formats.flatzinc.linearObjective
import com.eignex.klause.formats.flatzinc.parseFlatZinc
import com.eignex.klause.intProblem
import com.eignex.klause.ir.BoundOverride
import com.eignex.klause.ir.BoundsOverride
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.projection.FactorProjectionProviders
import com.eignex.klause.realProblem
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.plan.ExecutionOperation
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.plan.PreparedExecution
import com.eignex.klause.solver.plan.PreparedPlanDecline
import com.eignex.klause.solver.plan.ProblemPipeline
import com.eignex.klause.theory.BuiltInEncoderProvider
import com.eignex.klause.theory.Encoder
import com.eignex.klause.theory.EncoderProvider
import com.eignex.klause.theory.TheoryEncoding
import com.eignex.klause.util.Cancellation
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertSame
import kotlin.test.assertTrue

class SourceRoutingPolicyTest {
    private fun signedPair() = intProblem(
        arrayOf(IntDomain(-1, 1), IntDomain(-1, 1)),
        Linear(longArrayOf(2, 3), intArrayOf(0, 1), LinearOp.LE, 1),
    )

    private fun boundedPair() = intProblem(
        arrayOf(IntDomain(0, 2), IntDomain(0, 2)),
        Linear(longArrayOf(2, 3), intArrayOf(0, 1), LinearOp.LE, 4),
    )

    // One coefficient past the integers a binary64 value can hold.
    private fun wideObjective() = LinearObjective(intCoefficients = longArrayOf((1L shl 53) + 1, 0), constant = 7)

    // The built-in encoders, reporting each installation before it runs.
    private fun observedEncoders(onInstall: (TheoryEncoding) -> Unit) =
        FactorProjectionProviders(encoder = EncoderProvider { factor, target ->
            val selected = BuiltInEncoderProvider.select(factor, target)
            Encoder(selected.support, selected.requiredIntegers, selected.requiredBooleans) { view, encoding ->
                onInstall(encoding)
                selected.install(view, encoding)
            }
        })

    @Test
    fun `native finite setup should avoid unselected arithmetic installation`() {
        val source = boundedPair()
        for (engine in FiniteEngine.entries) {
            var charged = 0L
            var installations = 0
            val stop = ExecutionControl(Cancellation { charged >= 1000 }, WorkMeter { charged += it })
            val providers = observedEncoders { encoding ->
                installations++
                encoding.cancellation.charge(1000)
            }

            val invocation = prepareSource(
                SourceAttachment(source), engine = engine, providers = providers, cancellation = stop,
            )

            val route = assertIs<SourceProblemRoute.Finite>(invocation.route)
            assertSame(source, route.preparedPlan.originalSource)
            assertSame(providers, route.preparedPlan.factorProjections?.providers)
            assertTrue(assertNotNull(invocation.admission).runnable)
            assertEquals(0, installations)
            assertTrue(charged in 1L until 1000L)
        }
    }

    @Test
    fun `native finite setup should retain LP observation cancellation`() {
        val source = boundedPair()
        var stopped = false
        var observations = 0
        val stop = ExecutionControl { stopped }

        val invocation = SourceSetup.prepare(SourceSetupRequest(
            SourceAttachment(source), ExecutionOperation.SATISFY, FiniteEngine.BACKTRACK,
            cancellation = stop,
        )) {
            observations++
            stopped = true
        }

        val route = assertIs<SourceProblemRoute.UnsupportedOpen>(invocation.route)
        assertEquals(1, observations)
        assertEquals(PreparedPlanDecline.RESOURCE, route.preparedPlan.decline)
        assertNull(route.preparedPlan.componentPlan)
        assertSame(source, route.preparedPlan.originalSource)
    }

    @Test
    fun `an exact objective preference should retain required arithmetic installation`() {
        val source = signedPair()
        val objective = wideObjective()
        var installations = 0
        val providers = observedEncoders { installations++ }

        val invocation = prepareSource(
            SourceAttachment(source),
            ExecutionOperation.OPTIMIZE,
            objective = objective,
            maximize = true,
            providers = providers,
        )

        val route = assertIs<SourceProblemRoute.OpenTheory>(invocation.route)
        assertEquals(ProblemPipeline.EXACT_LIRA, route.request.route)
        assertSame(objective, route.request.objective)
        assertTrue(route.request.maximize)
        assertTrue(installations > 0)
    }

    @Test
    fun `native declaration inspection should retain its containing preparation allowance`() {
        val source = Problem(0, 16, Array(16) { IntDomain(0, 1) }, emptyArray())
        var charged = 0L
        val stop = ExecutionControl(Cancellation { charged > 0 }, WorkMeter { charged += it })

        val invocation = prepareSource(SourceAttachment(source), cancellation = stop)

        val route = assertIs<SourceProblemRoute.UnsupportedOpen>(invocation.route)
        assertTrue(charged > 0)
        assertEquals(PreparedPlanDecline.RESOURCE, route.preparedPlan.decline)
        assertNull(route.preparedPlan.componentPlan)
    }

    @Test
    fun `pure real setup should select exact arithmetic independently of the requested engine`() {
        val source = realProblem(realLower = doubleArrayOf(-1.0), realUpper = doubleArrayOf(1.0))

        for (engine in FiniteEngine.entries) {
            val invocation = prepareSource(SourceAttachment(source), engine = engine)

            val route = assertIs<SourceProblemRoute.OpenTheory>(invocation.route)
            assertEquals(ProblemPipeline.EXACT_LRA, route.request.route)
            assertSame(source, invocation.source.originalSource)
            assertSame(source, route.preparedPlan.originalSource)
        }
    }

    @Test
    fun `wide integral objective should retain its original direction on exact arithmetic`() {
        val source = signedPair()
        val objective = wideObjective()

        for (maximize in listOf(false, true)) {
            val invocation = prepareSource(
                SourceAttachment(source), ExecutionOperation.OPTIMIZE, objective = objective, maximize = maximize,
            )

            val route = assertIs<SourceProblemRoute.OpenTheory>(invocation.route)
            assertEquals(ProblemPipeline.EXACT_LIRA, route.request.route)
            assertSame(objective, route.request.objective)
            assertSame(objective, assertNotNull(invocation.preparedPlan).objective)
            assertEquals(maximize, route.request.maximize)
        }
    }

    @Test
    fun `an integral objective within exact floating range should retain finite execution`() {
        val source = signedPair()
        val objective = LinearObjective(intCoefficients = longArrayOf(1L shl 53, 0))

        val invocation = prepareSource(SourceAttachment(source), ExecutionOperation.OPTIMIZE, objective = objective)

        assertIs<SourceProblemRoute.Finite>(invocation.route)
        assertSame(invocation.preparedPlan, invocation.finiteShape().preparedPlan)
        assertSame(objective, invocation.finiteShape().linearObjective)
    }

    @Test
    fun `a wide constant should select exact arithmetic without overflowing an interval endpoint`() {
        val source = signedPair()
        val objective = LinearObjective(intCoefficients = longArrayOf(-1, 0), constant = Long.MAX_VALUE)

        val invocation = prepareSource(
            SourceAttachment(source), ExecutionOperation.OPTIMIZE, FiniteEngine.LOCAL_SEARCH, objective = objective,
        )

        val route = assertIs<SourceProblemRoute.OpenTheory>(invocation.route)
        assertSame(objective, route.request.objective)
        assertEquals(ProblemPipeline.EXACT_LIRA, route.request.route)
    }

    @Test
    fun `a stopped objective scan should decline required preparation`() {
        val source = signedPair()
        val objective = LinearObjective(intCoefficients = longArrayOf(1, 1))
        var charged = 0L
        val stop = ExecutionControl(Cancellation { charged > 0 }, WorkMeter { charged += it })

        val invocation = prepareSource(
            SourceAttachment(source), ExecutionOperation.OPTIMIZE, objective = objective, cancellation = stop,
        )

        val route = assertIs<SourceProblemRoute.UnsupportedOpen>(invocation.route)
        assertEquals(PreparedPlanDecline.RESOURCE, route.preparedPlan.decline)
        assertTrue(charged > 0)
    }

    @Test
    fun `inferred real product choices should preserve source factor identities on open polynomial routes`() {
        val program = parseFlatZinc(
            """
            var int: n;
            var 2.0..2.0: a;
            var float: b;
            var float: c;
            var float: d;
            var float: e;
            var float: f;
            constraint float_times(a, b, c);
            constraint float_times(d, e, f);
            solve satisfy;
            """.trimIndent(),
            exactFloats = true,
            semanticOverrides = SemanticOverrides(
                undeclaredIntegers = BoundsOverride(BoundOverride.Open, BoundOverride.Open),
            ),
        )

        val invocation = prepareSource(SourceAttachment(program.problem))

        val route = assertIs<SourceProblemRoute.IntegerPolynomial>(invocation.route)
        val projection = assertNotNull(assertIs<PreparedExecution.NonlinearInteger>(route.preparedPlan.execution)
            .projection)
        assertSame(program.problem, route.preparedPlan.originalSource)
        for (index in program.problem.factors.indices) {
            assertSame(program.problem.factors[index], projection.model.factors[index])
        }
        assertTrue(assertNotNull(invocation.admission).runnable)
    }
}
