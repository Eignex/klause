package com.eignex.klause.cli
import com.eignex.klause.cli.config.CliOptions
import com.eignex.klause.cli.config.RunContext
import com.eignex.klause.cli.driver.SolveCore
import com.eignex.klause.cli.driver.SourceRendering
import com.eignex.klause.cli.mode.MpsMode
import com.eignex.klause.cli.mode.SmtLibOutput
import com.eignex.klause.cli.output.ForwardingOutput
import com.eignex.klause.cli.output.Verdict
import com.eignex.klause.evidence.SourceValue
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solver.execution.LinearSourceConclusion
import com.eignex.klause.solver.execution.NativeEvidence
import com.eignex.klause.solver.execution.SourceExecutionResult
import com.eignex.klause.solver.open.OpenTheoryExecution
import com.eignex.klause.util.Cancellation
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFails
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class LinearSourcePublicationTest {
    @Test
    fun `a stopped source preparation should report unknown without requiring a completed binding`() {
        val source = sourceFile(
            ".mps",
            """
            ROWS
             N COST
            COLUMNS
             M0 'MARKER' 'INTORG'
             n COST 0
             M1 'MARKER' 'INTEND'
            BOUNDS
             FR B n
            ENDATA
            """.trimIndent(),
        )
        // The earliest stop that lands after the text is lowered and before its linear source is bound.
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
            """
            OBJSENSE
             MAX
            ROWS
             N COST
             L R
            COLUMNS
             M0 'MARKER' 'INTORG'
             n COST 1 R 2
             M1 'MARKER' 'INTEND'
            RHS
             RHS COST -0.1 R 7
            BOUNDS
             FR B n
            ENDATA
            """.trimIndent(),
        )
        val context = RunContext(CliOptions(engine = "fixed", exact = true))
        val solvable = MpsMode.newSession().load(source.absolutePath, context)
        val output = RecordingOutput(SmtLibOutput())

        SolveCore.solve(solvable, context, output)

        assertEquals(listOf("v n=3" to BigFraction.ofLong(31) * BigFraction.ofLong(10).reciprocal()),
            output.rationalIncumbents)
        val linear = assertNotNull(output.sourceResult)
        assertNull(linear.work)
        val native = assertIs<OpenTheoryExecution.Optimize>(assertIs<NativeEvidence.Open>(linear.evidence).execution)
        assertEquals(BigFraction.ofLong(31), assertNotNull(native.result.linearResult).value)
        assertEquals(Verdict.OPTIMAL, output.verdict)
    }

    @Test
    fun `zero work should retain unknown without a source publication`() {
        val source = sourceFile(
            ".mps",
            """
            OBJSENSE
             MAX
            ROWS
             N COST
             L R
            COLUMNS
             M0 'MARKER' 'INTORG'
             n COST 1 R 2
             M1 'MARKER' 'INTEND'
            RHS
             RHS R 7
            BOUNDS
             FR B n
            ENDATA
            """.trimIndent(),
        )
        val context = RunContext(
            CliOptions(
                engine = "fixed",
                exact = true,
                engineParams = listOf("node-limit=0"),
            ),
        )
        val solvable = MpsMode.newSession().load(source.absolutePath, context)
        val output = object : RecordingOutput(SmtLibOutput()) {
            override fun onArithmeticIncumbent(rendered: String, objective: SourceValue): Boolean =
                error("a stopped execution published a point")
        }

        SolveCore.solve(solvable, context, output)

        assertEquals(Verdict.UNKNOWN, output.verdict)
        assertEquals(TerminationReason.BudgetExhausted, output.verdictContext?.terminationReason)
    }

    @Test
    fun `an unknown linear source parameter should reject before execution`() {
        val source = sourceFile(
            ".mps",
            """
            ROWS
             N COST
            COLUMNS
             x COST 0
            BOUNDS
             FR B x
            ENDATA
            """.trimIndent(),
        )
        val context = RunContext(
            CliOptions(
                engine = "fixed",
                engineParams = listOf("unknown-source-knob=1"),
            ),
        )
        val solvable = MpsMode.newSession().load(source.absolutePath, context)

        val failure = assertFails { SolveCore.solve(solvable, context, SmtLibOutput()) }

        assertTrue("unknown-source-knob" in failure.message.orEmpty())
    }

    @Test
    fun `a checked native ray over an exact source should report unbounded`() {
        val source = sourceFile(
            ".mps",
            """
            ROWS
             N COST
            COLUMNS
             M0 'MARKER' 'INTORG'
             I COST -1
             M1 'MARKER' 'INTEND'
            BOUNDS
             PL B I
            ENDATA
            """.trimIndent(),
        )
        val context = RunContext(CliOptions(engine = "fixed", exact = true))
        val solvable = MpsMode.newSession().load(source.absolutePath, context)
        var retained: SourceExecutionResult? = null
        val output = object : ForwardingOutput(SmtLibOutput()) {
            override fun onLinearSourceResult(result: SourceExecutionResult) {
                retained = result
            }
        }

        SolveCore.solve(solvable, context, output)

        val result = assertNotNull(retained)
        assertIs<NativeEvidence.Open>(result.evidence)
        assertNull(result.work)
        assertEquals(LinearSourceConclusion.UNBOUNDED, result.linearSource?.conclusion)
    }
}
