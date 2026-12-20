package com.eignex.klause.cli
import com.eignex.klause.cli.config.CliOptions
import com.eignex.klause.cli.config.RunContext
import com.eignex.klause.cli.driver.SourceRendering
import com.eignex.klause.cli.driver.cliInvocationStats
import com.eignex.klause.cli.driver.sourceSolvable
import com.eignex.klause.formats.flatzinc.parseFlatZinc
import com.eignex.klause.ir.Problem
import com.eignex.klause.solver.pipeline.SourceProblemRoute
import com.eignex.klause.solver.result.RunStats
import com.eignex.klause.solver.result.SolveStats
import com.eignex.klause.solver.result.TerminationReason
import kotlin.test.Test
import kotlin.test.assertEquals

class CliInvocationStatsTest {

    @Test
    fun `interrupted source admission should report load without routing or a solve backend`() {
        val context = RunContext().apply { loadElapsedMs = 7L }
        val pipeline = SourceRendering.Interrupted(TerminationReason.Timeout)

        val pairs = cliInvocationStats(context, pipeline).pairs(SolveStats.EMPTY).toMap()

        assertEquals(mapOf("frontendLoadMs" to "7", "solvePipeline" to "interrupted"), pairs)
    }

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
}
