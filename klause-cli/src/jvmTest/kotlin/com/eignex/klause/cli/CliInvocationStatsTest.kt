package com.eignex.klause.cli
import com.eignex.klause.cli.config.CliOptions
import com.eignex.klause.cli.config.RunContext
import com.eignex.klause.cli.driver.SourceRendering
import com.eignex.klause.cli.driver.attachedSourceSolvable
import com.eignex.klause.cli.driver.cliInvocationStats
import com.eignex.klause.cli.driver.sourceSolvable
import com.eignex.klause.cli.mode.SmtLibMode
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.global.NValue
import com.eignex.klause.formats.flatzinc.parseFlatZinc
import com.eignex.klause.formats.smtlib.SmtLib
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solver.execution.NativeEvidence
import com.eignex.klause.solver.execution.SourceExecutionRequest
import com.eignex.klause.solver.open.OpenTheoryExecution
import com.eignex.klause.solver.open.OpenTheoryResult
import com.eignex.klause.solver.pipeline.execute
import com.eignex.klause.solver.plan.PreparedPlanDecline
import com.eignex.klause.solver.source.SourceAttachment
import com.eignex.klause.solver.source.SourceProblemRoute
import com.eignex.klause.solver.source.SourceSetup
import com.eignex.klause.stats.RunStats
import com.eignex.klause.stats.SolveStats
import com.eignex.klause.util.Cancellation
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNull
import kotlin.time.Duration.Companion.milliseconds
import kotlin.time.TestTimeSource

class CliInvocationStatsTest {

    @Test
    fun `routing snapshots should retain measured zero and stay owned by their invocation`() {
        val context = RunContext().apply {
            loadElapsedMs = 7L
            logRoute(SourceProblemRoute.Refuted, 0L)
        }
        val first = cliInvocationStats(context, SourceRendering.FiniteCp)

        context.resetInvocationStatistics()
        val second = cliInvocationStats(context, SourceRendering.FiniteCp)

        assertEquals("7", first.pairs(SolveStats.EMPTY).toMap()["frontendLoadMs"])
        assertEquals("0", first.pairs(SolveStats.EMPTY).toMap()["frontendRoutingMs"])
        assertEquals("refuted", first.pairs(SolveStats.EMPTY).toMap()["frontendRoutingOutcome"])
        assertEquals(mapOf("solvePipeline" to "finite-cp"), second.pairs(SolveStats.EMPTY).toMap())
    }

    @Test
    fun `the routing report should name the selected route`() {
        val constraints = mapOf(
            "finite" to "(declare-const b Bool) (assert b)",
            "open" to "(declare-const x Real) (assert (<= x 1))",
            "polynomial" to "(declare-const x Real) (assert (= (* x x) 2))",
            "native-formula" to "(declare-const x Int) (declare-const y Int) " +
                "(assert (= (* 2 x) (+ (* 2 y) 2))) (assert (= (* x y) 0))",
        )
        for ((name, script) in constraints) {
            val context = RunContext(CliOptions(engine = "cp"))

            SmtLibMode.newSession().load(sourceFile(".smt2", "$script (check-sat)").absolutePath, context)

            assertEquals(name, context.frontendRouting?.outcome, script)
        }
    }

    @Test
    fun `the routing report should name an open source without a complete route`() {
        val model = Problem.of(0, 2, Array(2) { IntDomain(0, 5) }, listOf(NValue(0, intArrayOf(1))),
            openIntHi = booleanArrayOf(false, true))
        val context = RunContext(CliOptions(engine = "cp"))

        sourceSolvable(model, null, false, context, { "" }, { "" })

        assertEquals("unsupported", context.frontendRouting?.outcome)
    }

    @Test
    fun `declared theory and reported backend should stay distinct from the selected pipeline`() {
        val model = Problem.of(
            0,
            0,
            emptyArray(),
            emptyList(),
            numRealVars = 1,
            realLower = doubleArrayOf(Double.NEGATIVE_INFINITY),
            realUpper = doubleArrayOf(Double.POSITIVE_INFINITY),
        )
        val context = RunContext(CliOptions(engine = "cp"))
        val pipeline = sourceSolvable(model, null, false, context, { "" }, { "" }).rendering

        val pairs = cliInvocationStats(RunContext(), pipeline)
            .pairs(SolveStats(run = RunStats(backend = "mixed"))).toMap()

        assertEquals("open-theory", pairs["solvePipeline"])
        assertEquals("exact_lra", pairs["declaredTheoryRoute"])
        assertEquals("mixed", pairs["reportedBackend"])
    }

    @Test
    fun `a positive tolerance polynomial should declare a numerical theory route`() {
        val source = """
            var 0.0..1.0: x; var float: y;
            constraint float_times(x, x, y);
            solve satisfy;
        """.trimIndent()
        val model = parseFlatZinc(source).problem
        val context = RunContext(CliOptions(engine = "cp"))
        val pipeline = sourceSolvable(model, null, false, context, { "" }, { "" }).rendering

        val pairs = cliInvocationStats(RunContext(), pipeline).pairs(SolveStats.EMPTY).toMap()

        assertEquals("numerical_nra", pairs["declaredTheoryRoute"])
    }

    @Test
    fun `heuristic execution should retain the source theory separately from its backend`() {
        val model = Problem.of(0, 0, emptyArray(), emptyList(), numRealVars = 1,
            realLower = doubleArrayOf(Double.NEGATIVE_INFINITY),
            realUpper = doubleArrayOf(Double.POSITIVE_INFINITY))
        val context = RunContext(CliOptions(engine = "ls"))
        val pipeline = sourceSolvable(model, null, false, context, { "" }, { "" }).rendering

        val pairs = cliInvocationStats(RunContext(), pipeline)
            .pairs(SolveStats(run = RunStats(backend = "local-search"))).toMap()

        assertEquals("open-theory", pairs["solvePipeline"])
        assertEquals("exact_lra", pairs["declaredTheoryRoute"])
        assertEquals("local-search", pairs["reportedBackend"])
    }

    @Test
    fun `timed out deferred SMT preparation should return a timeout decline`() {
        val script = """
            (set-logic QF_BV)
            (declare-const a (_ BitVec 8))
            (declare-const b (_ BitVec 8))
            (assert (= (bvadd a b) #x01))
            (check-sat)
        """.trimIndent()
        val clock = TestTimeSource()
        val deadline = clock.markNow() + 10.milliseconds
        var polls = 0
        val stop = object : Cancellation {
            override fun isCancelled(): Boolean {
                if (++polls > 5) clock += 20.milliseconds
                return deadline.hasPassedNow()
            }

            override fun deadline() = deadline
        }
        val context = RunContext(
            CliOptions(engine = "cp"),
            deadline = stop,
            presolveTimeCancellationOverride = ExecutionControl.Never,
        )
        val solvable = attachedSourceSolvable(
            SourceAttachment(SmtLib.parse(script), ProblemSettings()),
            context,
            { "" },
            admissionElapsedMs = 0L,
        )
        val invocation = requireNotNull(solvable.sourceInvocation)
        assertIs<SourceProblemRoute.Declined>(invocation.route)
        assertEquals("timeout", context.frontendRouting?.outcome)

        val execution = SourceSetup.execute(SourceExecutionRequest(invocation))

        assertNull(execution.evidence)
        assertEquals(TerminationReason.Timeout, execution.reason)
    }

    @Test
    fun `resource declined component layout should return a cancellation outcome`() {
        val factors = List(8) { index ->
            Linear.real(
                intArrayOf(),
                doubleArrayOf(),
                intArrayOf(index, index + 1),
                doubleArrayOf(1.0, 1.0),
                LinearOp.LE,
                10.0,
            )
        }
        val model = Problem.of(
            0,
            0,
            emptyArray(),
            factors,
            numRealVars = 9,
            realLower = DoubleArray(9) { Double.NEGATIVE_INFINITY },
            realUpper = DoubleArray(9) { Double.POSITIVE_INFINITY },
        )
        var polls = 0
        val context = RunContext(CliOptions(engine = "cp"), deadline = Cancellation { ++polls > 5 })
        val solvable = sourceSolvable(model, null, false, context, { "" }, { "" })
        val invocation = requireNotNull(solvable.sourceInvocation)
        val route = assertIs<SourceProblemRoute.UnsupportedOpen>(invocation.route)
        assertEquals(PreparedPlanDecline.RESOURCE, route.preparedPlan.decline)
        assertEquals("cancelled", context.frontendRouting?.outcome)

        val execution = SourceSetup.execute(SourceExecutionRequest(invocation))
        assertNull(execution.work)
        val open = assertIs<NativeEvidence.Open>(execution.evidence)
        val satisfy = assertIs<OpenTheoryExecution.Satisfy>(open.execution)
        val outcome = assertIs<OpenTheoryResult.Unknown>(satisfy.result)

        assertEquals(TerminationReason.Cancelled, outcome.reason)
    }
}
