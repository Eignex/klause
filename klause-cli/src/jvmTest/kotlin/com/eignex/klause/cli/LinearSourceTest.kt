package com.eignex.klause.cli

import com.eignex.klause.cli.config.CliOptions
import com.eignex.klause.cli.config.RunContext
import com.eignex.klause.cli.config.SourceOptions
import com.eignex.klause.cli.driver.SolveCore
import com.eignex.klause.cli.driver.SourceRendering
import com.eignex.klause.cli.driver.exactSourceStatement
import com.eignex.klause.cli.driver.reportResult
import com.eignex.klause.cli.mode.LinearSourceOutput
import com.eignex.klause.cli.mode.MpsMode
import com.eignex.klause.cli.mode.SmtLibMode
import com.eignex.klause.cli.mode.SmtLibOutput
import com.eignex.klause.cli.mode.renderLinearSourceWitness
import com.eignex.klause.cli.output.ArithmeticPublication
import com.eignex.klause.cli.output.ForwardingOutput
import com.eignex.klause.cli.output.Verdict
import com.eignex.klause.cli.output.linearNumericalSemantics
import com.eignex.klause.cli.output.linearOptimalityTolerance
import com.eignex.klause.cli.stats.RunClock
import com.eignex.klause.cli.stats.RunTimes
import com.eignex.klause.evidence.SourceValue
import com.eignex.klause.formats.mps.Mps
import com.eignex.klause.formats.mps.checkMpsWitness
import com.eignex.klause.formats.mps.mpsSemantics
import com.eignex.klause.formats.mps.toLinearSourceProblem
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.result.LinearOptimizationResult
import com.eignex.klause.solver.execution.LinearSourceConclusion
import com.eignex.klause.solver.execution.NativeEvidence
import com.eignex.klause.solver.execution.SourceExecutionRequest
import com.eignex.klause.solver.execution.SourceExecutionResult
import com.eignex.klause.solver.open.OpenTheoryExecution
import com.eignex.klause.solver.pipeline.execute
import com.eignex.klause.solver.source.ExecutionOptions
import com.eignex.klause.solver.source.SourceSetup
import com.eignex.klause.stats.SolveStats
import com.eignex.klause.util.Cancellation
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertSame
import kotlin.test.assertTrue
import kotlin.time.TestTimeSource

class LinearSourceTest {
    @Test
    fun `finite source attribution should follow accepted publication in original units`() {
        val cases = listOf(
            listOf(false, true, true, 1),
            listOf(true, true, true, 1),
            listOf(false, false, true, 1),
            listOf(false, true, false, 1),
            listOf(false, true, true, 2),
            listOf(true, true, true, 2),
        )
        for (entry in cases) {
            val maximize = entry[0] as Boolean
            val statistics = entry[1] as Boolean
            val accepted = entry[2] as Boolean
            val parallel = entry[3] as Int
            val source = sourceFile(
                ".mps",
                "OBJSENSE\n ${if (maximize) "MAX" else "MIN"}\nROWS\n N COST\nCOLUMNS\n" +
                    " M0 'MARKER' 'INTORG'\n n COST 0.3\n M1 'MARKER' 'INTEND'\nRHS\n RHS COST -0.1\n" +
                    "BOUNDS\n LO B n 1\n UP B n 2\nENDATA",
            )
            val context = RunContext(
                CliOptions(
                    engine = "cp", exact = true, parallel = parallel, statistics = statistics,
                    randomSeed = 17L, presolve = "off", lp = "off",
                    engineParams = listOf("arms=$parallel", "node-limit=32"),
                ),
            )
            val solvable = MpsMode.newSession().load(source.absolutePath, context)
            val points = mutableListOf<BigFraction>()
            val attributed = mutableListOf<BigFraction>()
            val output = object : RecordingOutput(LinearSourceOutput()) {
                override fun onArithmeticIncumbent(rendered: String, objective: SourceValue): Boolean {
                    points += assertIs<SourceValue.Rational>(objective).value
                    return accepted
                }
                override fun onImprovement(arm: String, objective: BigFraction, elapsedMs: Long) {
                    assertTrue(arm.isNotBlank() && elapsedMs >= 0L)
                    assertEquals(points.last(), objective)
                    attributed += objective
                }
                override fun onStatistics(stats: SolveStats, times: RunTimes, solutions: Long) = Unit
            }

            SolveCore.solve(solvable, context, output)

            assertIs<NativeEvidence.Finite>(output.sourceResult?.evidence)
            assertTrue(points.isNotEmpty())
            assertEquals(if (statistics && accepted) points.distinct() else emptyList(), attributed)
            val twoFifths = BigFraction.ofLong(2) * BigFraction.ofLong(5).reciprocal()
            val sevenTenths = BigFraction.ofLong(7) * BigFraction.ofLong(10).reciprocal()
            assertTrue(points.all { it == twoFifths || it == sevenTenths })
        }
    }

    @Test
    fun `an absolute envelope should publish its accepted set bound without a second tolerance band`() {
        val slack = BigFraction.ofLong(10_000_000).reciprocal()
        for (sense in ObjectiveSense.entries) {
            val source = sourceFile(
                ".mps",
                "OBJSENSE\n $sense\nROWS\n N COST\nCOLUMNS\n M0 'MARKER' 'INTORG'\n x COST 0\n" +
                    " M1 'MARKER' 'INTEND'\n r COST 1\nBOUNDS\n UP B x 1\n LO B r 1\n UP B r 2\nENDATA",
            )
            val context = RunContext(
                CliOptions(
                    engine = "mixed", parallel = 1, statistics = true, presolve = "off",
                    semanticOverrides = SemanticOverrides(
                        feasibilityTolerance = SourceTolerance(absolute = SemanticRational.of(slack.num, slack.den)),
                    ),
                    sourceOptions = SourceOptions(linearToleranceEnvelope = true),
                ),
            )
            val collected = mutableMapOf<String, String>()
            val output = object : ForwardingOutput(SmtLibOutput()) {
                override fun onAllowanceStatistics(pairs: List<Pair<String, String>>) = collected.putAll(pairs)
            }
            SolveCore.solve(MpsMode.newSession().load(source.absolutePath, context), context, output)

            val expected = if (sense == ObjectiveSense.MINIMIZE) BigFraction.ONE - slack
            else BigFraction.ofLong(2) + slack
            assertEquals(expected.toString(), collected["nativeObjectiveBound"])
            assertEquals("absolute-tolerance-envelope", collected["nativeObjectiveBoundScope"])
        }
    }

    @Test
    fun `finite output should publish its bound in original objective units`() {
        for (sense in ObjectiveSense.entries) {
            val source = sourceFile(
                ".mps",
                "OBJSENSE\n $sense\nROWS\n N COST\n G R\nCOLUMNS\n M0 'MARKER' 'INTORG'\n x COST 0.3 R 1\n" +
                    " M1 'MARKER' 'INTEND'\n r COST 0.3 R 1\nRHS\n RHS COST -0.1 R 0.5\n" +
                    "BOUNDS\n UP B x 1\n UP B r 1\nENDATA",
            )
            val context = RunContext(
                CliOptions(engine = "mixed", parallel = 1, statistics = true, presolve = "off", exact = true),
            )
            val collected = mutableMapOf<String, String>()
            var captured: SourceExecutionResult? = null
            val output = object : ForwardingOutput(SmtLibOutput()) {
                override fun onLinearSourceResult(result: SourceExecutionResult) {
                    captured = result
                }
                override fun onAllowanceStatistics(pairs: List<Pair<String, String>>) = collected.putAll(pairs)
            }
            SolveCore.solve(MpsMode.newSession().load(source.absolutePath, context), context, output)

            assertIs<NativeEvidence.Finite>(captured?.evidence)
            assertEquals(if (sense == ObjectiveSense.MINIMIZE) "1/4" else "7/10", collected["nativeObjectiveBound"])
            assertEquals(
                if (sense == ObjectiveSense.MINIMIZE) "lower" else "upper",
                collected["nativeObjectiveBoundDirection"],
            )
            assertEquals("false", collected["nativeObjectiveBoundStrict"])
            assertEquals("source", collected["nativeObjectiveBoundScope"])
        }
    }

    @Test
    fun `a stopped source preparation should report unknown without requiring a completed binding`() {
        val source = sourceFile(
            ".mps",
            "ROWS\n N COST\nCOLUMNS\n M0 'MARKER' 'INTORG'\n n COST 0\n M1 'MARKER' 'INTEND'\nBOUNDS\n FR B n\nENDATA",
        )
        val (context, solvable) = generateSequence(1) { it + 1 }.firstNotNullOf { limit ->
            var polls = 0
            val stopping = RunContext(CliOptions(engine = "fixed"), deadline = Cancellation { ++polls > limit })
            val loaded = MpsMode.newSession().load(source.absolutePath, stopping)
            if (loaded.rendering is SourceRendering.LinearSource) stopping to loaded else null
        }
        val output = object : RecordingOutput(SmtLibOutput()) {
            override fun onSolution(rendered: String, objective: Long?, continuousObjective: Double?) {
                error("a stopped preparation published a point")
            }
            override fun onArithmeticIncumbent(rendered: String, objective: SourceValue): Boolean =
                error("a stopped preparation published a point")
        }

        SolveCore.solve(solvable, context, output)

        val declined = assertNotNull(output.sourceResult)
        assertNull(declined.evidence)
        assertNotNull(declined.reason)
        assertEquals(Verdict.UNKNOWN, output.verdict)
    }

    @Test
    fun `open linear maximization should retain native payload beside original published cost`() {
        val source = sourceFile(
            ".mps",
            "OBJSENSE\n MAX\nROWS\n N COST\n L R\nCOLUMNS\n M0 'MARKER' 'INTORG'\n n COST 1 R 2\n" +
                " M1 'MARKER' 'INTEND'\nRHS\n RHS COST -0.1 R 7\nBOUNDS\n FR B n\nENDATA",
        )
        val context = RunContext(CliOptions(engine = "fixed", exact = true))
        val output = RecordingOutput(SmtLibOutput())

        SolveCore.solve(MpsMode.newSession().load(source.absolutePath, context), context, output)

        assertEquals(
            listOf("v n=3" to BigFraction.ofLong(31) * BigFraction.ofLong(10).reciprocal()),
            output.rationalIncumbents,
        )
        val linear = assertNotNull(output.sourceResult)
        assertNull(linear.work)
        val native = assertIs<OpenTheoryExecution.Optimize>(assertIs<NativeEvidence.Open>(linear.evidence).execution)
        assertEquals(BigFraction.ofLong(31), assertNotNull(native.result.linearResult).value)
        assertEquals(Verdict.OPTIMAL, output.verdict)
    }

    @Test
    fun `a checked native ray over an exact source should report unbounded`() {
        val source = sourceFile(
            ".mps",
            "ROWS\n N COST\nCOLUMNS\n M0 'MARKER' 'INTORG'\n I COST -1\n M1 'MARKER' 'INTEND'\nBOUNDS\n PL B I\nENDATA",
        )
        val context = RunContext(CliOptions(engine = "fixed", exact = true))
        var retained: SourceExecutionResult? = null
        val output = object : ForwardingOutput(SmtLibOutput()) {
            override fun onLinearSourceResult(result: SourceExecutionResult) {
                retained = result
            }
        }

        SolveCore.solve(MpsMode.newSession().load(source.absolutePath, context), context, output)

        val result = assertNotNull(retained)
        assertIs<NativeEvidence.Open>(result.evidence)
        assertNull(result.work)
        assertEquals(LinearSourceConclusion.UNBOUNDED, result.linearSource?.conclusion)
    }

    @Test
    fun `finite affine maximization should publish original fractional units`() {
        val source = sourceFile(
            ".mps",
            "OBJSENSE\n MAX\nROWS\n N COST\nCOLUMNS\n M0 'MARKER' 'INTORG'\n n COST 0.7\n" +
                " M1 'MARKER' 'INTEND'\nRHS\n RHS COST -0.1\nBOUNDS\n FX B n 3\nENDATA",
        )
        val expected = listOf("v n=3" to BigFraction.ofLong(11) * BigFraction.ofLong(5).reciprocal())
        for (engine in listOf("fixed", "cp", "mixed", "ls", "alns")) {
            val context = RunContext(
                CliOptions(
                    engine = engine,
                    exact = true,
                    parallel = 1,
                    randomSeed = 17L,
                    engineParams = listOf("node-limit=32"),
                ),
            )
            val solvable = MpsMode.newSession().load(source.absolutePath, context)
            val output = RecordingOutput(SmtLibOutput())

            SolveCore.solve(solvable, context, output)

            assertEquals(expected, output.rationalIncumbents, engine)
            if (engine in setOf("fixed", "cp", "mixed")) {
                assertEquals(Verdict.OPTIMAL, output.verdict, engine)
            } else {
                assertTrue(output.verdict == Verdict.OPTIMAL || output.verdict == Verdict.BEST_FOUND, engine)
            }
            assertSame(solvable.sourceInvocation?.source?.originalSource, output.sourceResult?.linearSource?.source)
            assertSame(solvable.sourceInvocation, output.sourceResult?.invocation)
        }
    }

    @Test
    fun `a multi term source objective should describe the exact published coordinates`() {
        val source = assertNotNull(
            Mps.parse("ROWS\n N COST\nCOLUMNS\n X COST 0.1\n Y COST 0.2\nBOUNDS\n FR B X\n FR B Y\nENDATA")
                .toLinearSourceProblem(),
        )
        val third = BigFraction.ofLong(3).reciprocal()
        val point = assertNotNull(source.checkMpsWitness(listOf(third, BigFraction.ofLong(2) * third)))
        val output = LinearSourceOutput()
        val text = captureStdout {
            output.onArithmeticIncumbent(
                renderLinearSourceWitness(point),
                SourceValue.Rational(assertNotNull(point.objective)),
            )
        }
        val objective = assertNotNull(BigFraction.ofDouble(0.1)) * third +
            assertNotNull(BigFraction.ofDouble(0.2)) * BigFraction.ofLong(2) * third
        assertEquals("o $objective\nv X=1/3 Y=2/3\n", text)
    }

    @Test
    fun `a float witness should print its own coordinates`() {
        val source = assertNotNull(
            Mps.parse(
                "ROWS\n N COST\n E R\nCOLUMNS\n M0 'MARKER' 'INTORG'\n I COST 1 R -1\n" +
                    " M1 'MARKER' 'INTEND'\n X R 1\nRHS\n RHS R 0\nBOUNDS\n BV B I\n LO B X 0\nENDATA",
            ).toLinearSourceProblem(),
        )
        val residual = assertNotNull(BigFraction.ofDouble(5e-14))
        val point = assertNotNull(source.checkMpsWitness(listOf(BigFraction.ZERO, residual)))
        assertEquals("v I=0 X=$residual", renderLinearSourceWitness(point))
    }

    @Test
    fun `accepted MPS objectives should retain original units and decimal formatting`() {
        val output = LinearSourceOutput()
        val half = BigFraction.ONE * BigFraction.ofLong(2).reciprocal()
        val text = captureStdout { output.onArithmeticIncumbent("v X=1/2", SourceValue.Rational(half)) }
        assertEquals("o 0.5\nv X=1/2\n", text)
    }

    @Test
    fun `a feasible verdict without a verified source witness should be unknown`() {
        val text = captureStdout { LinearSourceOutput().onComplete(Verdict.OPTIMAL) }
        assertTrue("s UNKNOWN" in text && "s SATISFIABLE" !in text, text)
    }

    @Test
    fun `a late exhausted budget should preserve a completed linear verdict`() {
        val cases = listOf(
            Verdict.OPTIMAL to "(assert (>= x 0))",
            Verdict.UNSATISFIABLE to "(assert (>= x 0)) (assert (<= x (- 1)))",
            Verdict.UNBOUNDED to "",
        )
        for ((expected, assertions) in cases) {
            val source = sourceFile(".smt2", "(declare-const x Real) $assertions (minimize x)")
            val context = RunContext(CliOptions(engine = "cp", parallel = 1, presolve = "off"))
            val solvable = SmtLibMode.newSession().load(source.absolutePath, context)
            val invocation = assertIs<SourceRendering.ExactSource>(solvable.rendering).invocation
            val execution = SourceSetup.execute(SourceExecutionRequest(invocation, ExecutionOptions()))
            val native = assertIs<NativeEvidence.Open>(execution.evidence).execution
            val linear = assertNotNull(assertIs<OpenTheoryExecution.Optimize>(native).result.linearResult)
            for (exhausted in listOf(false, true)) {
                var retained: LinearOptimizationResult? = null
                val output = object : RecordingOutput(SmtLibOutput()) {
                    override fun onLinearResult(result: LinearOptimizationResult) {
                        retained = result
                    }
                }
                reportResult(
                    exactSourceStatement(execution) { "point" },
                    output,
                    ArithmeticPublication(output),
                    clock = RunClock(TestTimeSource()),
                ) { exhausted }
                assertEquals(expected, output.verdict)
                assertSame(linear, retained)
                assertEquals(exhausted, assertNotNull(output.verdictContext).budgetExhausted)
            }
        }
    }

    @Test
    fun `zero tolerance override should preserve declared defaults separately`() {
        val policy = mpsSemantics.resolve(SemanticOverrides(feasibilityTolerance = SourceTolerance()))
        val exported = linearNumericalSemantics(policy)
        assertContains(
            exported.substringBefore("\"effective\":"),
            "\"feasibilityTolerance\":{\"absolute\":\"1/10000000\",\"relative\":\"0/1\"}",
        )
        assertContains(
            exported.substringAfter("\"effective\":"),
            "\"feasibilityTolerance\":{\"absolute\":\"0/1\",\"relative\":\"0/1\"}",
        )
    }

    @Test
    fun `exact MPS loading should print a zero optimality gap`() {
        val context = RunContext(CliOptions(exact = true))
        context.sourceOverrides(mpsSemantics)
        val exported = linearOptimalityTolerance(checkNotNull(context.sourceSemantics))
        assertContains(exported.substringAfter("\"effective\":"), "{\"absolute\":\"0/1\",\"relative\":\"0/1\"}")
    }
}
