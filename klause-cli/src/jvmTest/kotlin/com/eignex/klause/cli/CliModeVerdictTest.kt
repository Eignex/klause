package com.eignex.klause.cli

import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.cli.command.parseSolveOptions
import com.eignex.klause.cli.config.CliOptions
import com.eignex.klause.cli.config.RunContext
import com.eignex.klause.cli.driver.SolveCore
import com.eignex.klause.cli.mode.MODES
import com.eignex.klause.cli.mode.MiniZincMode
import com.eignex.klause.cli.mode.MiniZincOutput
import com.eignex.klause.cli.mode.SmtLibOutput
import com.eignex.klause.cli.output.Verdict
import com.eignex.klause.cli.output.VerdictContext
import com.eignex.klause.cli.output.sourceQualified
import com.eignex.klause.cli.stats.RunTimes
import com.eignex.klause.formats.flatzinc.flatZincSemantics
import com.eignex.klause.formats.flatzinc.parseFlatZinc
import com.eignex.klause.formats.smtlib.smtLibSemantics
import com.eignex.klause.ir.BoundOverride
import com.eignex.klause.ir.BoundsOverride
import com.eignex.klause.ir.EffectiveSourceSemantics
import com.eignex.klause.ir.FloatSemantics
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.open.OpenTheoryExecution
import com.eignex.klause.solver.pipeline.source
import com.eignex.klause.stats.ConflictAnalysisStats
import com.eignex.klause.stats.OpenTheoryClauseStats
import com.eignex.klause.stats.RunStats
import com.eignex.klause.stats.SearchStats
import com.eignex.klause.stats.SolveStats
import com.eignex.kumulant.stat.summary.SumResult
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.parseBigInt
import org.junit.BeforeClass
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class CliModeVerdictTest {
    companion object {
        private const val BOUND_ONLY_OBJECTIVE = "var 0.0..1.0: x :: output_var; solve minimize x;"

        @JvmStatic
        @BeforeClass
        fun initializeFloatMinimization() {
            solveFlatZinc(BOUND_ONLY_OBJECTIVE, "-s", "--presolve", "off")
        }
    }

    @Test
    fun `an unsupported numerical source should leave independent open arithmetic undecided`() {
        val out = solveFlatZinc(
            """
            var int: u;
            var int: v;
            var int: x :: output_var;
            var int: y :: output_var;
            constraint cumulative([u,v],[1,1],[1,1],1);
            constraint int_lin_le([2,3],[x,y],10);
            constraint int_lin_le([-4,-1],[x,y],-3);
            solve satisfy;
            """.trimIndent(),
            "-s", "--unbounded-int-lo", "open", "--unbounded-int-hi", "open", "--presolve", "off",
        )

        assertTrue("=====UNKNOWN=====" in out.lines(), out)
        assertFalse("lpPhase_EXACT_LADDER_" in out, out)
    }

    @Test
    fun `local search should publish root refutations with presolve disabled`() {
        for (operation in listOf("satisfy", "minimize x")) {
            val out = solveFlatZinc("var 0..1: x; constraint int_eq(x,0); constraint int_eq(x,1); solve $operation;",
                "-e", "localsearch", "--presolve", "off", "--lp", "off")

            assertTrue("=====UNSATISFIABLE=====" in out.lines(), out)
        }
    }

    @Test
    fun `finite unknown output should name its fixed work stop`() {
        for (engine in listOf("fixed", "backtrack", "localsearch")) {
            val out = solveFlatZinc("var 0..1: x; var 0..1: y; constraint int_ne(x,y); solve satisfy;",
                "-e", engine, "--presolve", "off", "--lp", "off", "--param", "node-limit=0")

            assertTrue("=====UNKNOWN=====" in out.lines(), out)
            assertTrue("fixed work exhausted" in out, out)
        }
    }

    @Test
    fun `source-qualified output should retain rational policy and the selected protocol terminal`() {
        val semantics = smtLibSemantics.resolve(SemanticOverrides(undeclaredReals = BoundsOverride(
            upper = BoundOverride.Value(SemanticRational.of(bigIntOf(1), bigIntOf(3))),
        )))

        val out = captureStdout {
            SmtLibOutput().sourceQualified(semantics, ";").apply {
                begin(optimize = false, maximize = false)
                onComplete(Verdict.UNSATISFIABLE)
            }
        }

        assertMentions(out, "; klause-source-semantics: format=SMTLIB", "unbounded-real-lo=open unbounded-real-hi=1/3")
        assertTrue(out.endsWith("unsat\n"), out)
    }

    @Test
    fun `caller integer bounds should qualify output and withhold default source terminal claims`() {
        val semantics = flatZincSemantics.resolve(
            SemanticOverrides(undeclaredIntegers = BoundsOverride(lower = BoundOverride.Value(-20))),
        )
        for (verdict in listOf(Verdict.UNSATISFIABLE, Verdict.UNBOUNDED, Verdict.OPTIMAL)) {
            val out = terminalOutput(semantics, verdict)

            assertTrue("unbounded-int-lo=-20 unbounded-int-hi=1000000" in out, out)
            assertTrue("${verdict.name.lowercase()} under caller integer bounds; no default-source proof" in out, out)
            assertTrue("=====UNSATISFIABLE=====" !in out && "=====UNBOUNDED=====" !in out, out)
            assertTrue("==========" !in out, out)
        }
    }

    @Test
    fun `opened integer bounds should keep a refutation and qualify the other terminal claims`() {
        val semantics = flatZincSemantics.resolve(
            SemanticOverrides(undeclaredIntegers = BoundsOverride(BoundOverride.Open, BoundOverride.Open)),
        )
        val withheld = "under caller integer bounds; no default-source proof"
        val terminals = mapOf(
            Verdict.UNSATISFIABLE to "=====UNSATISFIABLE=====",
            Verdict.UNBOUNDED to "% klause-source-claim: unbounded $withheld",
            Verdict.OPTIMAL to "% klause-source-claim: optimal $withheld",
        )
        for ((verdict, line) in terminals) {
            val out = terminalOutput(semantics, verdict)

            assertTrue(line in out.lines(), out)
            assertTrue("=====UNBOUNDED=====" !in out && "==========" !in out.lines(), out)
        }
    }

    @Test
    fun `caller real bounds should qualify output and withhold default source terminal claims`() {
        for ((lower, text) in listOf(
            SemanticRational.ofLong(-20) to "-20",
            SemanticRational.of(bigIntOf(-1), bigIntOf(2)) to "-1/2",
        )) {
            val semantics = flatZincSemantics.resolve(SemanticOverrides(
                undeclaredReals = BoundsOverride(lower = BoundOverride.Value(lower)),
            ))
            for (verdict in listOf(Verdict.UNSATISFIABLE, Verdict.UNBOUNDED, Verdict.OPTIMAL)) {
                val out = terminalOutput(semantics, verdict)

                assertMentions(out, "unbounded-real-lo=$text unbounded-real-hi=open", "no default-source proof")
                assertTrue("=====UNSATISFIABLE=====" !in out && "=====UNBOUNDED=====" !in out, out)
                assertTrue("==========" !in out, out)
            }
        }
    }

    @Test
    fun `unattained bound metadata should retain the caller range qualification`() {
        for (bounded in listOf(false, true)) {
            val bounds = if (bounded) BoundsOverride(upper = BoundOverride.Value(SemanticRational.ONE)) else null
            val program = parseFlatZinc(
                "var float: x; constraint float_lt(0.0, x); solve minimize x;",
                semanticOverrides = SemanticOverrides(floats = FloatSemantics.Continuous, undeclaredReals = bounds,
                    feasibilityTolerance = SourceTolerance()),
            )
            val result = BacktrackSolver.source(program.problem).optimizeOpen(
                LinearObjective(realCoefficients = doubleArrayOf(1.0)),
            )
            val linear = assertNotNull(assertIs<OpenTheoryExecution.Optimize>(result).result.linearResult)

            val out = captureStdout {
                MiniZincOutput(sourceSemantics = program.semantics).apply {
                    begin(optimize = true, maximize = false)
                    onLinearResult(linear)
                }
            }

            assertEquals(!bounded, "optimizationStatus=unattained-infimum" in out, out)
            assertEquals(!bounded, "objectiveBound=" in out, out)
        }
    }

    @Test
    fun `the exact flag should refute a FlatZinc float maximum over a bound that only tolerance admits`() {
        val model = "var 0.0..2.0: y :: output_var; var 200..200: n; var 0.0..200.0: nf; var 0.0..1.0: z; " +
            "var 0.0..2.0: m; constraint int2float(n,nf); constraint float_lin_eq([0.01,-1.0],[nf,y],0.0); " +
            "constraint float_max(y,z,m); solve satisfy;"

        val terminals = strictGapTerminals(model)

        assertEquals(mapOf("default" to "----------", "exact" to "=====UNSATISFIABLE====="), terminals)
    }

    // The CLI output of a FlatZinc `model` solved single-threaded under `args`, by the backtrack engine unless `-e`
    // names another.
    private val strictGapRows = "var 0.0..1.0: x :: output_var; var 0.0..1.0: y :: output_var; var 0.0..1.0: p; " +
        "constraint float_lt(x,y); constraint float_lin_lt([1.0,-1.0],[y,x],0.0000015);"

    @Test
    fun `single variable float rows should preserve feasibility slack`() {
        val source = "var 0.0..1.0: z :: output_var; constraint float_eq(z,0.3); " +
            "constraint float_le(z,0.29999995); solve satisfy;"

        val terminals = strictGapTerminals(source)

        assertEquals(mapOf("default" to "----------", "exact" to "=====UNSATISFIABLE====="), terminals)
    }

    private fun strictGapTerminals(model: String) =
        mapOf("default" to emptyArray<String>(), "exact" to arrayOf("--exact")).mapValues { (_, args) ->
            val lines = solveFlatZinc(model, *args).lines()
            assertFalse("==========" in lines, lines.joinToString("\n"))
            lines.first { it == "----------" || it == "=====UNSATISFIABLE=====" || it == "=====UNKNOWN=====" }
        }

    @Test
    fun `the exact flag should accept a strict row gap below the fixed margin beside a product`() {
        val terminals = strictGapTerminals("$strictGapRows constraint float_times(x,y,p); solve satisfy;")

        assertEquals(mapOf("default" to "=====UNSATISFIABLE=====", "exact" to "----------"), terminals)
    }

    @Test
    fun `numerical FlatZinc should publish a solution for a minimizing strict real inequality`() {
        val source = "var 0.0..10.0: x :: output_var; var 0.0..10.0: y :: output_var; " +
            "constraint float_lt(x,y); constraint float_eq(x,1.0); solve minimize y;"

        val out = solveFlatZinc(source)

        assertPrints(out, "----------", "==========")
        assertFalse("=====UNKNOWN=====" in out.lines(), out)
    }

    @Test
    fun `incomplete engines should accept a FlatZinc float bound that tolerance admits`() {
        val source = sourceFile(
            ".fzn",
            "var 0.0..2.0: y :: output_var; var 200..200: n; var 0.0..200.0: nf; " +
                "constraint int2float(n,nf); constraint float_lin_eq([0.01,-1.0],[nf,y],0.0); solve satisfy;",
        )
        for (name in listOf("localsearch", "alns")) {
            val context = RunContext(
                CliOptions(
                    engine = name,
                    parallel = 1,
                    randomSeed = 17,
                ),
            )
            val session = MiniZincMode.newSession()
            val solvable = session.load(source.absolutePath, context)

            val out = captureStdout { SolveCore.solve(solvable, context, session.output(context)) }

            assertTrue("y = 2.0;" in out.lines() && "=====UNSATISFIABLE=====" !in out, "$name: $out")
        }
    }

    private val gridProduct = "var 0.0..2.0: x; var 0.0..2.0: w; var 0.0..4.0: z; " +
        "constraint float_times(x,w,z); constraint float_eq(z,0.3);"

    @Test
    fun `a scaled integer operand should retain the slack of its defining float row`() {
        val source = """
            var 1..1: i;
            var float: raw;
            var 1.00000005..1.00000005: x;
            var 10.0..10.0: y;
            var 10.0000005..10.0000005: z :: output_var;
            constraint int2float(i, raw);
            constraint float_lin_eq([1.0, -1.0], [raw, x], 0.0);
            constraint float_times(x, y, z);
            solve satisfy;
        """.trimIndent()

        val output = solveFlatZinc(source, "-e", "cp")

        assertTrue("----------" in output.lines(), output)
    }

    @Test
    fun `incomplete engines should not refute a satisfiable source product`() {
        val outputs = listOf("localsearch", "alns").associateWith {
            solveFlatZinc("$gridProduct solve satisfy;", "-e", it, "--param", "node-limit=64")
        }

        assertTrue(outputs.values.all {
            "=====UNSATISFIABLE=====" !in it.lines() && "klause-float-claim" !in it
        }, "$outputs")
    }

    @Test
    fun `incomplete engines should withhold a refutation drawn from nominal product operands`() {
        val source = "var 1..1: a; var 1..1: b; var 1..1: i; var float: x; var 100.0..100.0: y; " +
            "var 0.0..400.0: z; constraint int_ne(a,b); constraint int2float(i,x); " +
            "constraint float_times(x,y,z); solve satisfy;"

        val outputs = listOf("localsearch", "alns").associateWith {
            solveFlatZinc(source, "-e", it, "--param", "node-limit=64")
        }

        assertTrue(outputs.values.all { "=====UNKNOWN=====" in it.lines() }, "$outputs")
    }

    @Test
    fun `local search should not refute a float product minimization through the grid`() {
        val out = solveFlatZinc("$gridProduct solve minimize x;", "-e", "localsearch", "--param", "node-limit=64")

        assertTrue("==========" !in out.lines() && "=====UNSATISFIABLE=====" !in out, out)
    }

    @Test
    fun `incomplete engines should satisfy a float equality the grid misses`() {
        val outputs = listOf("localsearch", "alns").associateWith {
            solveFlatZinc("var 0.0..1.0: x :: output_var; constraint float_lin_eq([3.0],[x],1.0); solve satisfy;",
                "-e", it).lines()
        }

        assertTrue(outputs.values.all {
            "x = 0.3333333333333333;" in it && "----------" in it && "==========" !in it
        }, "$outputs")
    }

    @Test
    fun `local search should refute a float model whose integer relations alone are infeasible`() {
        val out = solveFlatZinc("var 1..1: a; var 1..1: b; var 0.0..1.0: x; constraint int_ne(a,b); " +
            "constraint float_le(x,0.5); solve satisfy;", "-e", "localsearch")

        assertTrue("=====UNSATISFIABLE=====" in out.lines(), out)
    }

    @Test
    fun `the numerical product frontier should maximize over a bilinear relaxation gap`() {
        val source = """
            var 0.0..1.0: x; var 0.0..1.0: y; var float: z :: output_var;
            constraint float_lin_eq([1.0, 1.0], [x, y], 1.0);
            constraint float_times(x, y, z);
            solve maximize z;
        """.trimIndent()

        val output = solveFlatZinc(source, "--param", "node-limit=64")
        val value = output.lines().last { it.startsWith("z = ") }.removePrefix("z = ").removeSuffix(";").toDouble()
        assertTrue("==========" in output.lines(), output)
        assertEquals(0.25, value, 1e-4)
    }

    @Test
    fun `numerical optimization should preserve the bound when trying an interior point`() {
        val source = """
            var 0.0..1.0: t; var 0.0..1.0: u; var 0.0..1.0: v; var float: p;
            var 0.0..1.0: w :: output_var;
            constraint float_ne(t, 0.0);
            constraint float_times(u, v, p);
            solve maximize w;
        """.trimIndent()

        val output = solveFlatZinc(source, "--param", "node-limit=64")
        val value = output.lines().last { it.startsWith("w = ") }.removePrefix("w = ").removeSuffix(";").toDouble()
        assertTrue("==========" in output.lines(), output)
        assertEquals(1.0, value, 1e-4)
    }

    @Test
    fun `the mixed engine should refute an infeasible exact float product without the grid`() {
        val out = solveFlatZinc("$gridProduct constraint float_le(z,0.2); solve satisfy;", "-e", "mixed", "--exact")

        assertTrue("=====UNSATISFIABLE=====" in out.lines() && "klause-float-claim" !in out, out)
    }

    @Test
    fun `statistics should state whether a float source selected the private grid`() {
        val runs = mapOf("mixed" to arrayOf("-e", "mixed"), "localsearch -a" to arrayOf("-e", "localsearch", "-a"))

        val stats = runs.mapValues { (_, args) ->
            solveFlatZinc("$gridProduct solve satisfy;", "-s", *args).lines()
                .filter { it.startsWith("%%%mzn-stat: floatApproximation=") }
        }

        assertEquals(mapOf("mixed" to listOf("%%%mzn-stat: floatApproximation=false"),
            "localsearch -a" to listOf("%%%mzn-stat: floatApproximation=false")), stats)
    }

    @Test
    fun `SMT output should preserve arbitrary integers and rational objectives`() {
        for ((numerator, denominator) in listOf(
            "9223372036854775808" to 1,
            "9007199254740993" to 1,
            "-1" to 3,
        )) {
            val objective = BigFraction.of(parseBigInt(numerator), bigIntOf(denominator))
            val out = captureStdout {
                SmtLibOutput().apply {
                    begin(optimize = true, maximize = false)
                    onExactSolution("(model)", objective)
                    onComplete(Verdict.OPTIMAL)
                }
            }

            assertEquals("; objective=$objective\nsat\n(model)\nsat\n; optimizationStatus=optimal\n", out)
        }
    }

    private fun smt(context: VerdictContext, verdict: Verdict): String = captureStdout {
        SmtLibOutput().apply {
            onVerdictContext(context)
            onComplete(verdict)
        }
    }

    @Test
    fun `SMT interrupted incumbents should retain their objective without an optimum claim`() {
        val reasons = listOf(
            TerminationReason.Timeout,
            TerminationReason.BudgetExhausted,
            TerminationReason.Cancelled,
        )
        for (reason in reasons) {
            val out = captureStdout {
                SmtLibOutput().apply {
                    begin(optimize = true, maximize = false)
                    onSolution("(model)", 7L)
                    onVerdictContext(VerdictContext(terminationReason = reason))
                    onComplete(Verdict.BEST_FOUND)
                }
            }

            assertEquals("; objective=7\nsat\n(model)\nsat\n; optimizationStatus=best-found\n", out)
        }
    }

    @Test
    fun `SMT optimization without an incumbent should retain the stop cause`() {
        val out = captureStdout {
            SmtLibOutput().apply {
                begin(optimize = true, maximize = false)
                onVerdictContext(VerdictContext(terminationReason = TerminationReason.Timeout))
                onComplete(Verdict.UNKNOWN)
            }
        }

        assertEquals("unknown\n; optimizationStatus=unknown\n; wall timeout\n", out)
    }

    @Test
    fun `SMT-LIB statistics should distinguish native learning from open theory learning`() {
        val out = captureStdout {
            SmtLibOutput().onStatistics(
                SolveStats(
                    run = RunStats(backend = "backtrack"),
                    search = SearchStats(learnedClauses = SumResult(5.0)),
                    ca = ConflictAnalysisStats(notApplicable = SumResult(3.0), nonAsserting = SumResult(2.0)),
                    openTheoryClauses = OpenTheoryClauseStats(learned = 7),
                ),
                RunTimes(parseMs = 0L, totalMs = 0L),
                solutions = 0,
            )
        }

        assertMentions(out, "; learned=5", "; caNotApplicable=3", "; caNonAsserting=2", "; openLearned=7")
    }

    @Test
    fun `a decided verdict should carry no reason line`() {
        val out = smt(VerdictContext(), Verdict.SATISFIABLE)
        assertTrue("unknown" !in out, out)
    }

    @Test
    fun `every competition mode should name the cause of an unknown`() {
        for (mode in MODES.filterNot { it == MiniZincMode }) {
            val name = mode.names.first()
            val out = captureStdout {
                mode.newSession().output(RunContext()).apply {
                    onVerdictContext(VerdictContext(budgetExhausted = true))
                    onComplete(Verdict.UNKNOWN)
                }
            }
            assertTrue("budget exhausted" in out, "$name reported no cause: $out")
        }
    }

    @Test
    fun `the flatzinc mode should name the cause as a comment beside its terminator`() {
        val out = captureStdout {
            MiniZincOutput().apply {
                onVerdictContext(VerdictContext(budgetExhausted = true))
                onComplete(Verdict.UNKNOWN)
            }
        }
        assertEquals("=====UNKNOWN=====", out.lineSequence().first())
        assertTrue("% budget exhausted" in out, out)
    }

    @Test
    fun `the flatzinc mode should leave a decided verdict alone`() {
        val optimal = captureStdout {
            MiniZincOutput().apply {
                onVerdictContext(VerdictContext(budgetExhausted = true))
                onComplete(Verdict.OPTIMAL)
            }
        }
        val singleSatisfy = captureStdout {
            MiniZincOutput().apply {
                onVerdictContext(VerdictContext(budgetExhausted = true))
                onComplete(Verdict.SATISFIABLE)
            }
        }
        val exhaustedSatisfy = captureStdout {
            MiniZincOutput(enumerate = true).apply {
                onVerdictContext(VerdictContext(budgetExhausted = true))
                onComplete(Verdict.SATISFIABLE)
            }
        }
        assertEquals("==========", optimal.trim())
        assertEquals("", singleSatisfy.trim())
        assertEquals("==========", exhaustedSatisfy.trim())
    }

    @Test
    fun `flatzinc satisfy flags should print the complete search line only after exhausting solutions`() {
        val model = "var 1..3: x :: output_var; solve satisfy;"
        val cases = listOf(
            Triple(emptyArray<String>(), 1, false),
            Triple(arrayOf("-n", "1"), 1, false),
            Triple(arrayOf("-n", "2"), 2, false),
            Triple(arrayOf("-n", "3"), 3, false),
            Triple(arrayOf("-n", "5"), 3, true),
            Triple(arrayOf("-a"), 3, true),
        )
        for ((args, count, complete) in cases) {
            val out = solveFlatZinc(model, *args)
            val lines = out.lines()
            assertEquals(count, lines.count { it == "----------" }, "${args.toList()}: $out")
            assertEquals(complete, "==========" in lines, "${args.toList()}: $out")
        }
    }

    @Test
    fun `flatzinc unsatisfiable satisfy models should report UNSATISFIABLE without a complete line`() {
        val model = "var 1..1: x :: output_var; constraint int_gt(x, 1); solve satisfy;"
        for (args in listOf(emptyArray(), arrayOf("-a"), arrayOf("-n", "5"))) {
            val lines = solveFlatZinc(model, *args).lines()
            assertTrue("=====UNSATISFIABLE=====" in lines, "${args.toList()}: $lines")
            assertFalse("----------" in lines, "${args.toList()}: $lines")
            assertFalse("==========" in lines, "${args.toList()}: $lines")
        }
    }

    @Test
    fun `flatzinc optimization should print the complete line only when optimality is proved`() {
        for (sense in listOf("minimize", "maximize")) {
            val model = "var 1..3: x :: output_var; solve $sense x;"
            val proved = solveFlatZinc(model, "-e", "cp").lines()
            assertTrue("----------" in proved && "==========" in proved, "$sense proved: $proved")

            val heuristic = solveFlatZinc(
                model, "-e", "ls", "--presolve", "off", "--param", "node-limit=50",
            ).lines()
            assertTrue("----------" in heuristic, "$sense heuristic: $heuristic")
            assertFalse("==========" in heuristic, "$sense heuristic: $heuristic")
        }
    }

    private fun terminalOutput(semantics: EffectiveSourceSemantics, verdict: Verdict): String = captureStdout {
        MiniZincOutput(sourceSemantics = semantics).apply {
            begin(optimize = verdict != Verdict.UNSATISFIABLE, maximize = false)
            onComplete(verdict)
        }
    }
}

internal fun solveFlatZinc(model: String, vararg args: String): String {
    val source = sourceFile(".fzn", model)
    val parsed = parseSolveOptions(arrayOf(*args))
    val options = parsed.copy(
        engine = parsed.engine ?: "cp",
        parallel = parsed.parallel ?: 1,
        randomSeed = parsed.randomSeed ?: 17,
    )
    val context = RunContext(options)
    val session = MiniZincMode.newSession()
    val solvable = session.load(source.absolutePath, context)
    return captureStdout { SolveCore.solve(solvable, context, session.output(context)) }
}
