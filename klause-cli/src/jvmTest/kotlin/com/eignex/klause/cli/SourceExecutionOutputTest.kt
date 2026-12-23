package com.eignex.klause.cli
import com.eignex.klause.cli.config.CliOptions
import com.eignex.klause.cli.config.RunContext
import com.eignex.klause.cli.driver.SolveCore
import com.eignex.klause.cli.driver.SourceRendering
import com.eignex.klause.cli.driver.preparedSourceSolvable
import com.eignex.klause.cli.driver.reportNativeSatisfaction
import com.eignex.klause.cli.mode.SmtLibOutput
import com.eignex.klause.cli.output.Verdict
import com.eignex.klause.evidence.SourceValue
import com.eignex.klause.formats.smtlib.SmtLib
import com.eignex.klause.ir.LinearSourceProblem
import com.eignex.klause.ir.LinearSourceVariable
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.solver.pipeline.ExecutionOperation
import com.eignex.klause.solver.pipeline.FiniteEngine
import com.eignex.klause.solver.pipeline.OpenTheoryResult
import com.eignex.klause.solver.pipeline.PolynomialTheoryExecution
import com.eignex.klause.solver.pipeline.PolynomialTheoryStats
import com.eignex.klause.solver.pipeline.SourceAttachment
import com.eignex.klause.solver.pipeline.SourceExecutionKind
import com.eignex.klause.solver.pipeline.SourceSetup
import com.eignex.klause.solver.pipeline.SourceSetupRequest
import com.eignex.klause.solver.pipeline.executionKind
import com.eignex.klause.solver.result.TerminationReason
import com.eignex.klause.stats.SolveStats
import kotlin.test.Test
import kotlin.test.assertEquals

class SourceExecutionOutputTest {
    @Test
    fun `native source refutations should retain their verdict without a complete pool`() {
        val source = SourceAttachment(
            SmtLib.parse("(set-logic QF_NRA) (declare-const x Real) (assert (< (* x x) 0))"),
            ProblemSettings(),
        )
        val invocation = SourceSetup.prepare(SourceSetupRequest(
            source, ExecutionOperation.SATISFY, FiniteEngine.LOCAL_SEARCH,
        ))
        val rendering = SourceRendering.ExactSource(invocation) { error("a refutation has no witness") }
        val execution = PolynomialTheoryExecution(OpenTheoryResult.Unsat(SolveStats.EMPTY), PolynomialTheoryStats())
        val output = RecordingOutput(SmtLibOutput())

        reportNativeSatisfaction(execution, rendering, output, false, 0L, completePool = false)

        assertEquals(Verdict.UNSATISFIABLE, output.verdict)
        assertEquals(false, output.verdictContext?.completePool)
        assertEquals(null, output.verdictContext?.terminationReason)
    }

    @Test
    fun `native incomplete satisfaction should retain its stop reason`() {
        val source = SourceAttachment(
            SmtLib.parse("(set-logic QF_NRA) (declare-const x Real) (assert (< (* x x) 0))"),
            ProblemSettings(),
        )
        val invocation = SourceSetup.prepare(SourceSetupRequest(
            source, ExecutionOperation.SATISFY, FiniteEngine.LOCAL_SEARCH,
        ))
        val rendering = SourceRendering.ExactSource(invocation) { error("an incomplete result has no witness") }
        val execution = PolynomialTheoryExecution(
            OpenTheoryResult.Unknown(TerminationReason.BudgetExhausted, SolveStats.EMPTY), PolynomialTheoryStats(),
        )
        val output = RecordingOutput(SmtLibOutput())

        reportNativeSatisfaction(execution, rendering, output, false, 0L, completePool = false)

        assertEquals(Verdict.UNKNOWN, output.verdict)
        assertEquals(TerminationReason.BudgetExhausted, output.verdictContext?.terminationReason)
    }

    @Test
    fun `open linear satisfaction should publish a witness without an objective`() {
        val source = SourceAttachment(
            LinearSourceProblem(listOf(LinearSourceVariable("x", true)), emptyList()), ProblemSettings(),
        )
        val invocation = SourceSetup.prepare(SourceSetupRequest(
            source, ExecutionOperation.SATISFY, FiniteEngine.BACKTRACK,
        ))
        assertEquals(SourceExecutionKind.LINEAR, SourceSetup.executionKind(invocation))
        val solvable = preparedSourceSolvable(invocation, { error("open source is not finite") }, { "point" })
        val context = RunContext(CliOptions(engine = "cp"))
        val points = mutableListOf<String>()
        val output = object : RecordingOutput(SmtLibOutput()) {
            override fun onArithmeticIncumbent(rendered: String, objective: SourceValue): Boolean =
                error("satisfaction has no source objective")

            override fun onSolution(rendered: String, objective: Long?, continuousObjective: Double?) {
                points += rendered
                assertEquals(null, objective)
                assertEquals(null, continuousObjective)
            }
        }

        SolveCore.solve(solvable, context, output)

        assertEquals(listOf("point"), points)
        assertEquals(Verdict.SATISFIABLE, output.verdict)
    }
}
