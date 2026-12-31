package com.eignex.klause.cli

import com.eignex.klause.cli.command.parseSolveOptions
import com.eignex.klause.cli.config.CliOptions
import com.eignex.klause.cli.config.RunContext
import com.eignex.klause.cli.driver.SolveCore
import com.eignex.klause.cli.driver.SourceRendering
import com.eignex.klause.cli.mode.MiniZincMode
import com.eignex.klause.cli.mode.MiniZincOutput
import com.eignex.klause.cli.output.ForwardingOutput
import com.eignex.klause.evidence.SourceValue
import com.eignex.klause.formats.flatzinc.OznApplier
import com.eignex.klause.formats.flatzinc.parseFlatZinc
import com.eignex.klause.formats.flatzinc.writeFlatZincSolution
import com.eignex.klause.ir.FloatSemantics
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.plan.ExecutionStrategy
import com.eignex.klause.solver.result.QuadraticOptimizationResult
import com.eignex.util.numbers.BigFraction
import kotlin.math.sqrt
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class MiniZincModeTest {
    private val directions = listOf("minimize", "maximize")

    @Test
    fun `complete assignment capture should retain reconstructed hidden coordinates without changing model output`() {
        for (direction in directions) {
            val text = solveFlatZinc(
                "var 7..7: x :: output_var; var 0..28: hidden; " +
                    "constraint int_lin_eq([2,-1], [x,hidden], 0); solve $direction hidden;",
                "--output-complete-assignment",
            )
            assertTrue("x = 7;" in text.lines(), text)
            assertFalse("hidden = 14;" in text.lines(), text)
            assertPrints(
                text,
                "% klause-assignment: hidden = 14;",
                "% klause-assignment: _objective = 14;",
                "% klause-assignment-end",
            )
        }
    }

    @Test
    fun `complete assignment capture should decline float coordinates without publishing a partial point`() {
        for (direction in directions) {
            val text = solveFlatZinc(
                "var 0.0..1.0: x :: output_var; constraint float_eq(x,0.25); solve $direction x;",
                "--output-complete-assignment",
            )
            assertPrints(text, "% klause-assignment-unavailable: integer and Boolean coordinates required")
            assertFalse("% klause-assignment-begin:" in text, text)
        }
    }

    @Test
    fun `output reconstruction should retain independent scaled costs and original objective units`() {
        val outputModel = sourceFile(
            ".ozn",
            "int: cost_a; int: cost_b; int: total; " +
                """output ["costs = ", show(array1d(-2..-1, [cost_a,cost_b])), ";\n", """ +
                """"_objective = ", show(total), ";\n"];""",
        )
        for (direction in directions) {
            val model = """
                var 12811..12811: length_a; var 12811..12811: length_b;
                var 0..100: scaled_a; var 0..100: scaled_b;
                var 910..910: cost_a; var 1050..1050: cost_b; var 3000000000..3000014000: total;
                constraint int_lin_le([1,-1000], [length_a,scaled_a], 0);
                constraint int_lin_eq([1,-70], [cost_a,scaled_a], 0);
                constraint int_lin_le([1,-1000], [length_b,scaled_b], 0);
                constraint int_lin_eq([1,-70], [cost_b,scaled_b], 0);
                constraint int_lin_eq([1,1,-1], [cost_a,cost_b,total], -3000000000);
                solve $direction total;
            """.trimIndent()
            val text = solveFlatZinc(model, "--ozn", outputModel.absolutePath)
            assertTrue("910, 1050" in text, text)
            assertPrints(text, "_objective = 3000001960;", "==========")
        }
    }

    @Test
    fun `automatic complete and mixed loading should solve and render an off grid original optimum`() {
        for (direction in directions) {
            val source = sourceFile(
                ".fzn",
                "var 0.0..1.0: x :: output_var; constraint float_eq(x,0.25); solve $direction x;",
            )
            for (engine in listOf("cp", "mixed")) {
                val context = RunContext(CliOptions(engine = engine, parallel = 1))
                val session = MiniZincMode.newSession()
                val solvable = session.load(source.absolutePath, context)
                val invocation = assertNotNull(solvable.sourceInvocation)
                assertTrue(ExecutionStrategy.COMPLETE in assertNotNull(invocation.admission).arms)
                val output = captureStdout { SolveCore.solve(solvable, context, session.output(context)) }
                assertTrue("x = 0.25;" in output, output)
                assertTrue("==========" in output.lines(), output)
                assertFalse("private-grid" in output, output)
            }
        }
    }

    @Test
    fun `exact nonlinear float optimization should retain continuous semantics without a grid`() {
        for (direction in directions) {
            val source = sourceFile(
                ".fzn",
                "var 0.0..1.0: x :: output_var; var 0.0..1.0: y :: output_var; " +
                    "constraint float_eq(x,0.25); constraint float_times(x,x,y); solve $direction y;",
            )
            val context = RunContext(
                parseSolveOptions(arrayOf("--exact")).copy(engine = "cp", parallel = 1, randomSeed = 17),
            )
            val session = MiniZincMode.newSession()
            val solvable = session.load(source.absolutePath, context)
            val invocation = assertNotNull(solvable.sourceInvocation)
            assertEquals(FloatSemantics.Continuous, invocation.source.semantics.effective.floats)
            val text = captureStdout { SolveCore.solve(solvable, context, session.output(context)) }

            assertPrints(text, "y = 0.0625;", "==========")
            assertFalse("klause-grid-verdict" in text, text)
            assertFalse("klause-float-claim" in text, text)
        }
    }

    @Test
    fun `exact nonlinear float optimization should print an irrational optimum as its nearest binary64 value`() {
        for (direction in directions) {
            val text = solveFlatZinc(
                "var 0.0..2.0: x :: output_var; var 0.0..4.0: y; " +
                    "constraint float_times(x,x,y); constraint float_eq(y,2.0); solve $direction x;",
                "--exact",
            )
            assertTrue("x = ${sqrt(2.0)};" in text.lines(), text)
        }
    }

    @Test
    fun `an unattained source boundary should retain its witness without an optimum terminator`() {
        for (direction in directions) {
            val source = sourceFile(
                ".fzn",
                "var 0..1: i :: output_var; var float: r :: output_var; var float: x :: output_var; " +
                    "var float: y :: output_var; constraint int2float(i,r); constraint float_times(r,x,y); " +
                    "constraint float_lt(0.0,x); constraint float_lt(x,1.0); solve $direction x;",
            )
            val context = RunContext(CliOptions(engine = "cp", parallel = 1, randomSeed = 17, exact = true))
            val session = MiniZincMode.newSession()
            var terminalResult: QuadraticOptimizationResult? = null
            val output = object : ForwardingOutput(session.output(context)) {
                override fun onQuadraticResult(rendered: String?, result: QuadraticOptimizationResult) {
                    terminalResult = result
                    super.onQuadraticResult(rendered, result)
                }
            }
            val text = captureStdout { SolveCore.solve(session.load(source.absolutePath, context), context, output) }

            val limit = assertIs<QuadraticOptimizationResult.UnattainedLimit>(terminalResult)
            val point = assertNotNull(limit.incumbent.value.rational)
            val expected = if (direction == "minimize") BigFraction.ZERO else BigFraction.ONE
            val status = if (direction == "minimize") "unattained-infimum" else "unattained-supremum"
            assertEquals(expected, limit.bound.value.rational)
            assertEquals(1, text.lines().count { it == "----------" }, text)
            assertPrints(text, "% objective=$point", "% optimizationStatus=$status")
            assertFalse("==========" in text.lines(), text)
        }
    }

    @Test
    fun `incomplete optimization should omit the complete search line`() {
        for (direction in directions) {
            val out = solveFlatZinc(
                "var 1..3: x :: output_var; solve $direction x;",
                "-e", "ls", "--presolve", "off", "--param", "node-limit=50",
            )
            val lines = out.lines()
            assertTrue("----------" in lines, out)
            assertFalse("==========" in lines, out)
        }
    }

    @Test
    fun `bounded int to float products should publish a source witness`() {
        val source = sourceFile(
            ".fzn",
            "var 1..2: n :: output_var; var 1.0..2.0: nf :: output_var; var 1.0..4.0: x :: output_var; " +
                "var 4.0..4.0: y :: output_var; constraint int2float(n,nf); " +
                "constraint float_times(nf,x,y); solve satisfy;",
        )
        for (engine in listOf("cp", "ls")) {
            for (exact in listOf(false, true)) {
                val context = RunContext(CliOptions(engine = engine, exact = exact, parallel = 1, randomSeed = 17))
                val session = MiniZincMode.newSession()
                val solvable = session.load(source.absolutePath, context)
                if (exact || engine == "ls") assertEquals(SourceRendering.FiniteCp, solvable.rendering)
                val text = captureStdout { SolveCore.solve(solvable, context, session.output(context)) }
                assertTrue("----------" in text.lines(), text)
                assertFalse("=====UNKNOWN=====" in text.lines(), text)
                assertTrue("y = 4.0;" in text.lines() || "y = 4;" in text.lines(), text)
            }
        }
    }

    @Test
    fun `finite enumeration should list the requested assignments and mark only exhaustion`() {
        val source = sourceFile(
            ".fzn",
            "var 0..2: k :: output_var; var 0..2: j :: output_var; constraint int_le(k,j); solve satisfy;",
        )
        for (engine in listOf("fixed", "cp", "mixed", "ls", "alns")) {
            for (cap in listOf(2, null)) {
                val context = RunContext(
                    CliOptions(
                        engine = engine,
                        allSolutions = true,
                        solutionCap = cap?.toLong(),
                        parallel = 1,
                        randomSeed = 17,
                    ),
                )
                val session = MiniZincMode.newSession()
                val solvable = session.load(source.absolutePath, context)
                val out = captureStdout { SolveCore.solve(solvable, context, session.output(context)) }
                assertEquals(cap ?: 6, out.lines().count { it == "----------" }, "$engine/$cap: $out")
                assertEquals(cap == null, "==========" in out.lines(), "$engine/$cap: $out")
            }
        }
    }

    @Test
    fun `continuous enumeration should report unknown without a completeness marker`() {
        val sources = listOf(
            "var 0.0..1.0: x; constraint float_lin_eq([3.0],[x],1.0); solve satisfy;",
            "var 0.0..1.0: x; var 0.0..1.0: y; constraint float_eq(x,0.25); " +
                "constraint float_times(x,x,y); solve satisfy;",
        ).map { sourceFile(".fzn", it) }
        for (engine in listOf("mixed", "localsearch", "alns")) {
            for (input in sources) {
                val context = RunContext(
                    CliOptions(engine = engine, allSolutions = true, parallel = 1, randomSeed = 17),
                )
                val session = MiniZincMode.newSession()
                val solvable = session.load(input.absolutePath, context)
                val output = captureStdout { SolveCore.solve(solvable, context, session.output(context)) }
                assertTrue("=====UNKNOWN=====" in output.lines(), output)
                assertTrue("==========" !in output.lines(), output)
            }
        }
    }

    @Test
    fun `flatzinc satisfy flags should match expected solution count and terminator`() {
        val three = "var 1..3: x :: output_var; solve satisfy;"
        val unsat = "var 1..1: x :: output_var; constraint int_gt(x, 1); solve satisfy;"
        val cases = listOf(
            listOf("default satisfy", three, emptyList<String>(), 1, null),
            listOf("-n 1 satisfy", three, listOf("-n", "1"), 1, null),
            listOf("-n 2 satisfy", three, listOf("-n", "2"), 2, null),
            listOf("-n 3 satisfy", three, listOf("-n", "3"), 3, null),
            listOf("-n 5 satisfy", three, listOf("-n", "5"), 3, "=========="),
            listOf("-a satisfy", three, listOf("-a"), 3, "=========="),
            listOf("default unsat", unsat, emptyList<String>(), 0, "=====UNSATISFIABLE====="),
            listOf("-a unsat", unsat, listOf("-a"), 0, "=====UNSATISFIABLE====="),
            listOf("-n 5 unsat", unsat, listOf("-n", "5"), 0, "=====UNSATISFIABLE====="),
        )
        for (entry in cases) {
            val label = entry[0] as String

            @Suppress("UNCHECKED_CAST")
            val args = entry[2] as List<String>
            val expectedSolutions = entry[3] as Int
            val expectedTerminal = entry[4] as String?
            val out = solveFlatZinc(entry[1] as String, *args.toTypedArray())
            val lines = out.lines()
            assertEquals(expectedSolutions, lines.count { it == "----------" }, "$label: $out")
            assertEquals(expectedTerminal == "==========", "==========" in lines, "$label: $out")
            assertEquals(
                expectedTerminal == "=====UNSATISFIABLE=====",
                "=====UNSATISFIABLE=====" in lines,
                "$label: $out",
            )
        }
    }

    @Test
    fun `published objective should use the selected coordinate semantics`() {
        val third = BigFraction.ofLong(3).reciprocal()
        val sample = Sample(BooleanArray(0), LongArray(0), doubleArrayOf(third.toDouble()), listOf(third))
        for (direction in directions) {
            for (exact in listOf(false, true)) {
                val program = parseFlatZinc("var float: x :: output_var; solve $direction x;", exactFloats = exact)
                for (ozn in listOf(false, true)) {
                    val rendered = if (ozn) {
                        OznApplier("float: x; output [\"x = \", show(x), \";\\n\"];").render(program, sample)
                    } else {
                        writeFlatZincSolution(program, sample)
                    }
                    val output = MiniZincOutput(sourceSemantics = program.semantics, floatSource = true)
                    val text = captureStdout { output.onArithmeticIncumbent(rendered, SourceValue.Rational(third)) }
                    val expected = if (exact) {
                        third.toString()
                    } else {
                        text.lineSequence().first { it.startsWith("x = ") }.removePrefix("x = ").removeSuffix(";")
                    }
                    assertEquals(listOf("% objective=$expected"), text.lines().filter { it.startsWith("% objective=") })
                }
            }
        }
    }

    @Test
    fun `exact coordinate metadata should retain its own objective without the output flag`() {
        val third = BigFraction.ofLong(3).reciprocal()
        val sample = Sample(BooleanArray(0), LongArray(0), doubleArrayOf(third.toDouble()), listOf(third))
        for (direction in directions) {
            for (exact in listOf(false, true)) {
                val program = parseFlatZinc("var float: x :: output_var; solve $direction x;", exactFloats = exact)
                for (ozn in listOf(false, true)) {
                    val text = if (ozn) {
                        OznApplier("float: x; output [show(x)];").render(program, sample)
                    } else {
                        writeFlatZincSolution(program, sample)
                    }
                    assertPrints(text, "% klause-exact: x = 1/3;", "% klause-exact: _objective = 1/3;")
                }
            }
        }
    }
}
