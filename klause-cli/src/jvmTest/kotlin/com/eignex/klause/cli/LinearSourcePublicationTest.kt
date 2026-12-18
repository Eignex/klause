package com.eignex.klause.cli
import com.eignex.klause.cli.config.CliOptions
import com.eignex.klause.cli.config.RunContext
import com.eignex.klause.cli.driver.SolveCore
import com.eignex.klause.cli.driver.linearSourceSolvable
import com.eignex.klause.cli.mode.SmtLibOutput
import com.eignex.klause.cli.output.ForwardingOutput
import com.eignex.klause.cli.output.Verdict
import com.eignex.klause.cli.output.VerdictContext
import com.eignex.klause.ir.LinearSourceObjective
import com.eignex.klause.ir.LinearSourceProblem
import com.eignex.klause.ir.LinearSourceRow
import com.eignex.klause.ir.LinearSourceTerm
import com.eignex.klause.ir.LinearSourceVariable
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SourceFormat
import com.eignex.klause.ir.SourceSemantics
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.solver.evidence.SourceValue
import com.eignex.klause.solver.pipeline.LinearSourceConclusion
import com.eignex.klause.solver.pipeline.OpenTheoryExecution
import com.eignex.klause.solver.pipeline.SourceAttachment
import com.eignex.klause.solver.pipeline.SourceExecutionResult
import com.eignex.klause.solver.result.TerminationReason
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFails
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class LinearSourcePublicationTest {
    @Test
    fun `a stopped source preparation should report unknown without requiring a completed binding`() {
        val source = LinearSourceProblem(listOf(LinearSourceVariable("n", true)), emptyList())
        val context = RunContext(
            CliOptions(engine = "fixed"),
            deadlineAtMs = nowMillis() - 1L,
        )
        val solvable = linearSourceSolvable(SourceAttachment(source, ProblemSettings()), context, {
            error("a stopped preparation published a point")
        })
        var completed: Verdict? = null
        var retained: SourceExecutionResult? = null
        val output = object : ForwardingOutput(SmtLibOutput()) {
            override fun onLinearSourceResult(result: SourceExecutionResult) {
                retained = result
            }
            override fun onComplete(verdict: Verdict) {
                completed = verdict
            }
        }

        SolveCore.solve(solvable, context, output)

        assertIs<SourceExecutionResult.Declined>(retained)
        assertEquals(Verdict.UNKNOWN, completed)
    }

    @Test
    fun `open linear maximization should retain native payload beside original published cost`() {
        val source = LinearSourceProblem(
            listOf(LinearSourceVariable("n", true)),
            listOf(LinearSourceRow(listOf(LinearSourceTerm(0, SemanticRational.ofLong(2))),
                upper = SemanticRational.ofLong(7))),
            LinearSourceObjective(listOf(LinearSourceTerm(0, SemanticRational.ONE)),
                SemanticRational.of(BIG_ONE, bigIntOf(10)), ObjectiveSense.MAXIMIZE),
            SourceSemantics(SourceFormat.MPS, feasibilityTolerance = SourceTolerance()).resolve(),
        )
        val context = RunContext(CliOptions(engine = "fixed"))
        val solvable = linearSourceSolvable(SourceAttachment(source, ProblemSettings()), context, {
            "n=${it.values.single()}"
        })
        val values = mutableListOf<BigFraction>()
        var retained: SourceExecutionResult? = null
        var completed: Verdict? = null
        val output = object : ForwardingOutput(SmtLibOutput()) {
            override fun onArithmeticIncumbent(rendered: String, objective: SourceValue): Boolean {
                assertEquals("n=3", rendered)
                values += assertIs<SourceValue.Rational>(objective).value
                return true
            }
            override fun onLinearSourceResult(result: SourceExecutionResult) {
                retained = result
            }
            override fun onComplete(verdict: Verdict) {
                completed = verdict
            }
        }

        SolveCore.solve(solvable, context, output)

        assertEquals(listOf(BigFraction.ofLong(31) * BigFraction.ofLong(10).reciprocal()), values)
        val native = assertIs<OpenTheoryExecution.Optimize>(assertIs<SourceExecutionResult.Linear>(retained).result)
        assertEquals(BigFraction.ofLong(31), assertNotNull(native.result.linearResult).value)
        assertEquals(Verdict.OPTIMAL, completed)
    }

    @Test
    fun `zero work should retain unknown without a source publication`() {
        val source = LinearSourceProblem(
            listOf(LinearSourceVariable("n", true)),
            listOf(LinearSourceRow(listOf(LinearSourceTerm(0, SemanticRational.ofLong(2))),
                upper = SemanticRational.ofLong(7))),
            LinearSourceObjective(listOf(LinearSourceTerm(0, SemanticRational.ONE)),
                sense = ObjectiveSense.MAXIMIZE),
            SourceSemantics(SourceFormat.MPS, feasibilityTolerance = SourceTolerance()).resolve(),
        )
        val context = RunContext(
            CliOptions(
                engine = "fixed",
                engineParams = listOf("node-limit=0"),
            ),
        )
        val solvable = linearSourceSolvable(SourceAttachment(source, ProblemSettings()), context, {
            error("a stopped execution published a point")
        })
        var completed: Verdict? = null
        var reason: TerminationReason? = null
        val output = object : ForwardingOutput(SmtLibOutput()) {
            override fun onComplete(verdict: Verdict) {
                completed = verdict
            }
            override fun onVerdictContext(context: VerdictContext) {
                reason = context.terminationReason
            }
        }

        SolveCore.solve(solvable, context, output)

        assertEquals(Verdict.UNKNOWN, completed)
        assertEquals(TerminationReason.BudgetExhausted, reason)
    }

    @Test
    fun `a source rendering veto should withhold the optimum marker`() {
        val source = LinearSourceProblem(
            listOf(LinearSourceVariable("n", true, SemanticRational.ONE, SemanticRational.ONE)), emptyList(),
            LinearSourceObjective(listOf(LinearSourceTerm(0, SemanticRational.ONE))),
        )
        val context = RunContext(CliOptions(engine = "fixed"))
        val solvable = linearSourceSolvable(SourceAttachment(source, ProblemSettings()), context, { "n=1" })
        var attempted = false
        var completed: Verdict? = null
        val output = object : ForwardingOutput(SmtLibOutput()) {
            override fun onArithmeticIncumbent(rendered: String, objective: SourceValue): Boolean {
                attempted = true
                return false
            }
            override fun onComplete(verdict: Verdict) {
                completed = verdict
            }
        }

        SolveCore.solve(solvable, context, output)

        assertTrue(attempted)
        assertEquals(Verdict.UNKNOWN, completed)
    }

    @Test
    fun `an unknown linear source parameter should reject before execution`() {
        val source = LinearSourceProblem(
            listOf(LinearSourceVariable("x", false)), emptyList(),
            semantics = SourceSemantics(SourceFormat.MPS, feasibilityTolerance = SourceTolerance(
                absolute = SemanticRational.of(BIG_ONE, bigIntOf(1_000_000)),
            )).resolve(),
        )
        val context = RunContext(
            CliOptions(
                engine = "fixed",
                engineParams = listOf("unknown-source-knob=1"),
            ),
        )
        val solvable = linearSourceSolvable(SourceAttachment(source, ProblemSettings()), context, {
            error("an invalid invocation published a point")
        })

        val failure = assertFails { SolveCore.solve(solvable, context, SmtLibOutput()) }

        assertTrue("unknown-source-knob" in failure.message.orEmpty())
    }

    @Test
    fun `a checked native ray over an exact source should report unbounded`() {
        val source = LinearSourceProblem(
            listOf(LinearSourceVariable("I", true, lower = SemanticRational.ZERO)),
            emptyList(),
            LinearSourceObjective(listOf(LinearSourceTerm(0, SemanticRational.ofLong(-1)))),
            SourceSemantics(SourceFormat.MPS).resolve(),
        )
        val context = RunContext(CliOptions(engine = "fixed"))
        val solvable = linearSourceSolvable(SourceAttachment(source, ProblemSettings()), context, {
            "I=${it.values.single()}"
        })
        var retained: SourceExecutionResult? = null
        val output = object : ForwardingOutput(SmtLibOutput()) {
            override fun onLinearSourceResult(result: SourceExecutionResult) {
                retained = result
            }
        }

        SolveCore.solve(solvable, context, output)

        val result = assertIs<SourceExecutionResult.Linear>(retained)
        assertEquals(LinearSourceConclusion.UNBOUNDED, result.linearSource?.conclusion)
    }
}
