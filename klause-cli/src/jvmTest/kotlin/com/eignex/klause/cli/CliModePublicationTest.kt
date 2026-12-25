package com.eignex.klause.cli
import com.eignex.klause.cli.config.CliOptions
import com.eignex.klause.cli.config.RunContext
import com.eignex.klause.cli.config.SourceOptions
import com.eignex.klause.cli.driver.Solvable
import com.eignex.klause.cli.driver.SolveCore
import com.eignex.klause.cli.driver.SourceRendering
import com.eignex.klause.cli.driver.exactSourceStatement
import com.eignex.klause.cli.driver.polynomialAssignment
import com.eignex.klause.cli.driver.reportResult
import com.eignex.klause.cli.mode.MiniZincOutput
import com.eignex.klause.cli.mode.MpsMode
import com.eignex.klause.cli.mode.SmtLibMode
import com.eignex.klause.cli.mode.SmtLibOutput
import com.eignex.klause.cli.output.ArithmeticPublication
import com.eignex.klause.cli.output.ForwardingOutput
import com.eignex.klause.cli.output.Verdict
import com.eignex.klause.cli.output.VerdictContext
import com.eignex.klause.cli.stats.RunClock
import com.eignex.klause.evidence.SourceValue
import com.eignex.klause.ir.OptimalityTolerance
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.result.LinearOptimizationResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solver.execution.NativeEvidence
import com.eignex.klause.solver.execution.SourceAnswer
import com.eignex.klause.solver.execution.SourceExecutionCallbacks
import com.eignex.klause.solver.execution.SourceExecutionRequest
import com.eignex.klause.solver.execution.SourceExecutionResult
import com.eignex.klause.solver.open.OpenTheoryAssignment
import com.eignex.klause.solver.pipeline.execute
import com.eignex.klause.solver.result.QuadraticOptimizationResult
import com.eignex.klause.solver.source.ExecutionOptions
import com.eignex.klause.solver.source.SourceSetup
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import java.io.IOException
import kotlin.coroutines.cancellation.CancellationException
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertSame
import kotlin.test.assertTrue
import kotlin.time.TestTimeSource

class CliModePublicationTest {
    private val clock = RunClock(TestTimeSource())

    @Test
    fun `an MPS envelope gap completion should report optimal while retaining its proved bound`() {
        val source = sourceFile(
            ".mps",
            """
            ROWS
             N COST
             G R
            COLUMNS
             M0 'MARKER' 'INTORG'
             x COST 1 R 2
             M1 'MARKER' 'INTEND'
            RHS
             RHS R 1
            BOUNDS
             PL B x
            ENDATA
            """.trimIndent(),
        )
        val context = RunContext(
            CliOptions(
                engine = "fixed", parallel = 1, presolve = "off",
                semanticOverrides = SemanticOverrides(
                    feasibilityTolerance = SourceTolerance(SemanticRational.of(bigIntOf(1), bigIntOf(10))),
                    optimalityTolerance = OptimalityTolerance(SemanticRational.ONE),
                ),
                sourceOptions = SourceOptions(linearToleranceEnvelope = true),
            ),
        )
        val output = RecordingOutput(SmtLibOutput())

        SolveCore.solve(MpsMode.newSession().load(source.absolutePath, context), context, output)

        val optimum = assertIs<SourceAnswer.Optimal>(assertNotNull(output.sourceResult).answer)
        assertEquals(Verdict.OPTIMAL, output.verdict)
        assertEquals(
            SourceValue.Rational(BigFraction.of(bigIntOf(9), bigIntOf(20))),
            assertNotNull(optimum.gapBound).value,
        )
    }

    @Test
    fun `ordinary source publication failure should leave a later invocation independent`() {
        val source = sourceFile(".smt2", "(declare-const x Real) (assert (= (* 3 x) 1)) (minimize (+ 7 x)) (check-sat)")
        val context = RunContext(CliOptions(engine = "fixed", parallel = 1, presolve = "off"))
        val session = SmtLibMode.newSession()
        val expected = IOException("closed linear consumer")
        var terminal = false
        val failed = object : ForwardingOutput(session.output(context)) {
            override fun onArithmeticIncumbent(rendered: String, objective: SourceValue): Boolean {
                assertFalse(terminal)
                throw expected
            }
            override fun onVerdictContext(context: VerdictContext) {
                terminal = true
            }
        }
        val healthy = RecordingOutput(session.output(context))

        val solvable = session.load(source.absolutePath, context)
        assertIs<SourceRendering.ExactSource>(solvable.rendering)
        assertSame(expected, assertFailsWith<IOException> { SolveCore.solve(solvable, context, failed) })
        val later = RunContext(CliOptions(engine = "fixed", parallel = 1, presolve = "off"))
        SolveCore.solve(solvable, later, healthy)

        assertFalse(terminal)
        assertEquals(listOf(BigFraction.ofLong(22) * BigFraction.ofLong(3).reciprocal()),
            healthy.rationalIncumbents.map { it.second })
        assertEquals(Verdict.OPTIMAL, healthy.verdict)
    }

    @Test
    fun `an ordinary source rendering veto should withhold its witness and terminal metadata`() {
        val source = sourceFile(".smt2", "(declare-const x Real) (assert (= x 1)) (minimize 7) (check-sat)")
        val context = RunContext(CliOptions(engine = "fixed", parallel = 1, presolve = "off"))
        val session = SmtLibMode.newSession()
        var checked = 0
        val output = object : RecordingOutput(session.output(context)) {
            override fun arithmeticSourceValue(objective: SourceValue): SourceValue? {
                checked++
                return null
            }
            override fun onArithmeticIncumbent(rendered: String, objective: SourceValue): Boolean =
                error("a rejected source rendering cannot reach publication")

            override fun onLinearResult(result: LinearOptimizationResult) =
                error("a rejected source rendering cannot justify terminal metadata")
        }

        val solvable = session.load(source.absolutePath, context)
        assertIs<SourceRendering.ExactSource>(solvable.rendering)
        SolveCore.solve(solvable, context, output)

        assertTrue(checked > 0)
        assertEquals(Verdict.UNKNOWN, output.verdict)
    }

    @Test
    fun `cancellation from the second arithmetic publication should survive cleanup without terminal claims`() {
        val source = sourceFile(
            ".smt2",
            "(declare-const b Bool) (declare-const x Real) (assert (= x (ite b 0 1))) " +
                "(minimize (- 7 (* x x))) (check-sat)",
        )
        val context = RunContext(CliOptions(engine = "cp", parallel = 1, randomSeed = 17))
        val session = SmtLibMode.newSession()
        val expected = CancellationException("consumer cancelled")
        val values = mutableListOf<BigFraction>()
        val output = object : RecordingOutput(session.output(context)) {
            override fun onArithmeticIncumbent(rendered: String, objective: SourceValue): Boolean {
                assertNull(verdictContext)
                values += assertNotNull(assertIs<SourceValue.Algebraic>(objective).value.rational)
                if (values.size == 2) throw expected
                return true
            }
            override fun onComplete(verdict: Verdict) = error("cancelled publication cannot emit a terminal claim")
        }

        assertSame(
            expected,
            assertFailsWith<CancellationException> {
                SolveCore.solve(session.load(source.absolutePath, context), context, output)
            },
        )

        assertEquals(listOf(BigFraction.ofLong(7), BigFraction.ofLong(6)), values)
        assertNull(output.verdictContext)
    }

    @Test
    fun `ordinary linear CLI should keep a feasible witness distinct from its strict infimum`() {
        val text = solveSource(
            ".smt2",
            "(declare-const x Real) (assert (> x 0)) (minimize (+ 5 x)) (check-sat)",
            "-e", "cp", "--presolve", "off",
        )

        assertPrints(
            text, "sat", "; optimizationStatus=unattained-infimum", "; objectiveBound=5",
            "; objectiveBoundDirection=lower", "; objectiveBoundStrict=true",
        )
        assertEquals(1, text.lines().count { it.startsWith("; objective=") }, text)
        assertFalse("; objective=5.0" in text.lines(), text)
        assertFalse("; optimizationStatus=optimal" in text.lines(), text)
    }

    @Test
    fun `ordinary mixed linear CLI should preserve an integer recession claim`() {
        val text = solveSource(
            ".smt2",
            "(set-option :produce-models true) (declare-const i Int) (declare-const x Real) " +
                "(assert (= x (to_real i))) (minimize (+ 5 i)) (check-sat) (get-model)",
            "-e", "cp", "--presolve", "off",
        )

        assertPrints(text, "sat", "; optimizationStatus=unbounded")
        assertEquals(1, text.lines().count { it.startsWith("; objective=") }, text)
        assertTrue("(define-fun i () Int" in text || "(define-fun |i| () Int" in text, text)
        assertTrue("(define-fun x () Real" in text || "(define-fun |x| () Real" in text, text)
        assertFalse("; optimizationStatus=optimal" in text.lines(), text)
    }

    @Test
    fun `linear callbacks should publish source improvements before cancellation`() {
        val protocol = SmtLibOutput()
        val values = mutableListOf<BigFraction>()
        var returned = false
        val output = object : ForwardingOutput(protocol) {
            override fun onArithmeticIncumbent(rendered: String, objective: SourceValue): Boolean {
                assertFalse(returned)
                values += assertIs<SourceValue.Rational>(objective).value
                return protocol.onArithmeticIncumbent(rendered, objective)
            }
        }
        val publication = ArithmeticPublication(output)
        val solvable = openSource(
            "(declare-const a Bool) (declare-const b Bool) (declare-const x Real) (assert (= (* 3 x) 1)) " +
                "(minimize (- 7 (+ (ite a 2 0) (ite b 1 0))))",
        )
        val rendering = assertIs<SourceRendering.ExactSource>(solvable.rendering)
        lateinit var execution: SourceExecutionResult

        val text = captureStdout {
            output.begin(optimize = true, maximize = false)
            execution = solvable.executePublishing(publication, ExecutionControl { values.size == 2 })
            returned = true
            reportResult(exactSourceStatement(execution, rendering.render), output, publication, clock)
        }

        assertEquals(listOf(BigFraction.ofLong(7), BigFraction.ofLong(6)), values)
        assertEquals(TerminationReason.Cancelled, execution.reason)
        assertEquals(2, text.lines().count { it.startsWith("; objective=") })
        assertTrue("; optimizationStatus=best-found" in text.lines(), text)
    }

    @Test
    fun `linear nonattainment metadata should not republish its feasible witness`() {
        val solvable = openSource("(declare-const x Real) (assert (> x 0)) (minimize x)")
        val rendering = assertIs<SourceRendering.ExactSource>(solvable.rendering)
        val output = SmtLibOutput()
        val publication = ArithmeticPublication(output)
        lateinit var execution: SourceExecutionResult

        val progress = captureStdout {
            output.begin(optimize = true, maximize = false)
            execution = solvable.executePublishing(publication)
        }
        val terminal = captureStdout {
            reportResult(exactSourceStatement(execution, rendering.render), output, publication, clock)
        }

        assertTrue("define-fun x" in progress, progress)
        assertFalse("; objective=0\n" in progress, progress)
        assertFalse("define-fun" in terminal, terminal)
        assertFalse("; objective=" in terminal, terminal)
        assertPrints(
            terminal, "; objectiveBound=0", "; objectiveBoundStrict=true", "; optimizationStatus=unattained-infimum",
        )
    }

    @Test
    fun `a published incumbent should be reported after the stop interrupts rendering`() {
        val output = RecordingOutput(SmtLibOutput())
        val publication = ArithmeticPublication(output)
        val solvable = openSource("(declare-const x Real) (assert (>= x 0)) (minimize x)")

        captureStdout {
            val execution = solvable.executePublishing(publication)
            reportResult(
                exactSourceStatement(execution) { throw CancellationException("deadline") },
                output, publication, clock,
            )
        }

        assertEquals(Verdict.OPTIMAL, output.verdict)
    }

    @Test
    fun `a proof whose point stayed unpublished should be unknown without a reason`() {
        val solvable = openSource("(declare-const x Real) (assert (>= x 0)) (minimize x)")
        val execution = SourceSetup.execute(
            SourceExecutionRequest(assertNotNull(solvable.sourceInvocation), ExecutionOptions()),
        )
        val output = RecordingOutput(SmtLibOutput())

        reportResult(
            exactSourceStatement(execution) { throw CancellationException("interrupted") },
            output, ArithmeticPublication(output), clock,
        )

        assertIs<SourceAnswer.Optimal>(execution.answer)
        assertEquals(Verdict.UNKNOWN, output.verdict)
        assertNull(assertNotNull(output.verdictContext).terminationReason)
    }

    @Test
    fun `cancelled linear admission should print unknown without an assignment`() {
        val output = SmtLibOutput()
        val publication = ArithmeticPublication(output)
        val solvable = openSource("(declare-const x Real) (minimize x)")

        val text = captureStdout {
            output.begin(optimize = true, maximize = false)
            val execution = solvable.executePublishing(publication, ExecutionControl { true })
            reportResult(
                exactSourceStatement(execution) { error("no source witness") }, output, publication, clock,
            )
        }

        assertEquals("unknown\n; optimizationStatus=unknown\n; cancelled\n", text)
        assertEquals(0L, publication.solutions)
    }

    @Test
    fun `linear unbounded completion should retain the emitted witness without a duplicate objective`() {
        val output = SmtLibOutput()
        val publication = ArithmeticPublication(output)
        val solvable = openSource("(declare-const x Real) (minimize x)")
        val rendering = assertIs<SourceRendering.ExactSource>(solvable.rendering)
        lateinit var execution: SourceExecutionResult

        val progress = captureStdout {
            output.begin(optimize = true, maximize = false)
            execution = solvable.executePublishing(publication)
        }
        val terminal = captureStdout {
            reportResult(exactSourceStatement(execution, rendering.render), output, publication, clock)
        }

        assertTrue("define-fun x" in progress, progress)
        assertFalse("optimizationStatus" in progress, progress)
        assertEquals("sat\n; optimizationStatus=unbounded\n", terminal)
        assertEquals(1L, publication.solutions)
    }

    @Test
    fun `finite SMT improvements should each stream a complete model before completion`() {
        val output = SmtLibOutput()
        val first = "(\n  (define-fun i () Int 0)\n)"
        val second = "(\n  (define-fun i () Int 1)\n)"

        val progress = captureStdout {
            output.begin(optimize = true, maximize = true)
            output.onSolution(first, 7L)
            output.onSolution(second, 9L)
        }
        val terminal = captureStdout { output.onComplete(Verdict.OPTIMAL) }

        assertEquals("; objective=7\nsat\n$first\n; objective=9\nsat\n$second\n", progress)
        assertEquals("sat\n; optimizationStatus=optimal\n", terminal)
    }

    @Test
    fun `arithmetic SMT witnesses should stream before terminal proof status`() {
        val output = SmtLibOutput()
        val publication = ArithmeticPublication(output)
        val model = "(\n  (define-fun x () Real (/ 1.0 3.0))\n)"

        val progress = captureStdout {
            output.begin(optimize = true, maximize = false)
            publication.publish(model, SourceValue.Rational(BigFraction.ONE * BigFraction.ofLong(3).reciprocal()))
        }
        val terminal = captureStdout {
            publication.publish(model, SourceValue.Rational(BigFraction.ONE * BigFraction.ofLong(3).reciprocal()))
            output.onComplete(Verdict.OPTIMAL)
        }

        assertEquals("; objective=1/3\nsat\n$model\n", progress)
        assertEquals("sat\n; optimizationStatus=optimal\n", terminal)
    }

    @Test
    fun `arithmetic algebraic publication should separate a source optimum from its witness`() {
        val source = sourceFile(".smt2", "(declare-const x Real) (assert (= (* x x) 2)) (assert (> x 0)) (minimize x)")
        val solvable = SmtLibMode.newSession().load(source.absolutePath, RunContext(CliOptions(engine = "cp")))
        val pipeline = assertIs<SourceRendering.ExactSource>(solvable.rendering)
        val execution = SourceSetup.execute(
            SourceExecutionRequest(assertNotNull(solvable.sourceInvocation), ExecutionOptions()),
        )
        val result = assertIs<NativeEvidence.Quadratic>(execution.evidence).execution.result
        val point = assertIs<QuadraticOptimizationResult.Optimal>(result).incumbent
        val model = pipeline.render(polynomialAssignment(point.sample))
        val output = SmtLibOutput()
        val publication = ArithmeticPublication(output)

        val progress = captureStdout {
            output.begin(optimize = true, maximize = false)
            publication.publish(model, SourceValue.Algebraic(point.value))
        }
        val terminal = captureStdout {
            reportResult(exactSourceStatement(execution, pipeline.render), output, publication, clock)
        }

        assertPrints(progress, "; objective=(root-obj (+ (- 2) (* 1 (^ x 2))) 2)", "sat")
        assertTrue(progress.indexOf("sat\n") < progress.indexOf(model), progress)
        assertTrue(model in progress, progress)
        assertFalse("optimizationStatus" in progress, progress)
        assertFalse("; objective=" in terminal, terminal)
        assertFalse("define-fun" in terminal, terminal)
        assertPrints(terminal, "; objectiveBound=(root-obj (+ (- 2) (* 1 (^ x 2))) 2)", "; optimizationStatus=optimal")
    }

    @Test
    fun `arithmetic FlatZinc publication should keep its solution and terminal separators`() {
        val output = MiniZincOutput()
        val publication = ArithmeticPublication(output)
        val rendered = "% objective=1\nx = 1;\n----------\n"

        val progress = captureStdout {
            publication.publish(rendered, SourceValue.Rational(BigFraction.ONE))
        }
        val terminal = captureStdout {
            publication.publish(rendered, SourceValue.Rational(BigFraction.ONE))
            output.onComplete(Verdict.OPTIMAL)
        }

        assertEquals("% objective=1\nx = 1;\n----------\n", progress)
        assertEquals("==========\n", terminal)
    }

    @Test
    fun `exact FlatZinc should optimize a continuous objective in either direction`() {
        for ((direction, expected) in listOf("minimize" to -1.5, "maximize" to 1.5)) {
            val output = solveSource(
                ".fzn",
                """
                var float: x :: output_var;
                constraint float_le(-1.5, x);
                constraint float_le(x, 1.5);
                solve $direction x;
                """.trimIndent(),
                "--exact", "--output-objective", "-e", "cp",
            )

            assertMentions(output, "_objective = $expected;", "==========")
        }
    }

    private fun openSource(text: String): Solvable = SmtLibMode.newSession().load(
        sourceFile(".smt2", text).absolutePath, RunContext(CliOptions(engine = "cp", parallel = 1, presolve = "off")),
    )

    private fun Solvable.executePublishing(
        publication: ArithmeticPublication,
        cancellation: ExecutionControl = ExecutionControl.Never,
    ): SourceExecutionResult {
        val rendering = assertIs<SourceRendering.ExactSource>(this.rendering)
        return SourceSetup.execute(
            SourceExecutionRequest(rendering.invocation, ExecutionOptions(), cancellation = cancellation),
            SourceExecutionCallbacks(onLinearIncumbent = { accepted ->
                publication.publish(accepted.value, accepted.version) {
                    rendering.render(OpenTheoryAssignment.Sampled(accepted.sample))
                }
            }),
        )
    }
}
