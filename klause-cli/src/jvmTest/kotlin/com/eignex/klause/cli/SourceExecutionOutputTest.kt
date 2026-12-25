package com.eignex.klause.cli
import com.eignex.klause.cli.config.CliOptions
import com.eignex.klause.cli.config.RunContext
import com.eignex.klause.cli.driver.FiniteRun
import com.eignex.klause.cli.driver.ResultStatement
import com.eignex.klause.cli.driver.SolveCore
import com.eignex.klause.cli.driver.preparedSourceSolvable
import com.eignex.klause.cli.driver.reportResult
import com.eignex.klause.cli.mode.SmtLibOutput
import com.eignex.klause.cli.output.ArithmeticPublication
import com.eignex.klause.cli.output.Verdict
import com.eignex.klause.cli.stats.RunClock
import com.eignex.klause.cli.stats.RunTimes
import com.eignex.klause.evidence.SourceValue
import com.eignex.klause.ir.LinearSourceProblem
import com.eignex.klause.ir.LinearSourceVariable
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.execution.SourceAnswer
import com.eignex.klause.solver.open.OpenTheoryAssignment
import com.eignex.klause.solver.plan.ExecutionOperation
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.source.SourceAttachment
import com.eignex.klause.solver.source.SourceExecutionKind
import com.eignex.klause.solver.source.SourceSetup
import com.eignex.klause.solver.source.SourceSetupRequest
import com.eignex.klause.solver.source.executionKind
import com.eignex.klause.stats.RunStats
import com.eignex.klause.stats.SolveStats
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.time.TestTimeSource

class SourceExecutionOutputTest {
    private val clock = RunClock(TestTimeSource())
    private val value = SourceValue.Rational(BigFraction.ONE)
    private val unbounded = SourceAnswer.Unbounded(
        OpenTheoryAssignment.Sampled(Sample(booleanArrayOf(), longArrayOf())), value,
    )

    private fun undecided(
        stats: SolveStats = SolveStats.EMPTY,
        reason: TerminationReason? = null,
        finite: FiniteRun? = null,
    ) = ResultStatement(SourceAnswer.Undecided(), stats, reason, completePool = false, finite = finite)

    private fun reported(statement: ResultStatement): RecordingOutput {
        val output = RecordingOutput(SmtLibOutput())
        reportResult(statement, output, ArithmeticPublication(output), clock)
        return output
    }

    @Test
    fun `native source refutations should retain their verdict without a complete pool`() {
        val statement = ResultStatement(SourceAnswer.Infeasible, SolveStats.EMPTY, completePool = false)

        val output = reported(statement)

        assertEquals(Verdict.UNSATISFIABLE, output.verdict)
        assertEquals(false, output.verdictContext?.completePool)
        assertEquals(null, output.verdictContext?.terminationReason)
    }

    @Test
    fun `native incomplete satisfaction should retain its stop reason`() {
        val output = reported(undecided(reason = TerminationReason.BudgetExhausted))

        assertEquals(Verdict.UNKNOWN, output.verdict)
        assertEquals(TerminationReason.BudgetExhausted, output.verdictContext?.terminationReason)
    }

    @Test
    fun `the reported times should come from the clock of the run and not from the engine clock`() {
        val clock = scriptedClock(0L, 30L, 40L).apply { sourceRead() }
        val reported = mutableListOf<RunTimes>()
        val output = object : RecordingOutput(SmtLibOutput()) {
            override fun onStatistics(stats: SolveStats, times: RunTimes, solutions: Long) {
                reported += times
            }
        }
        val statement = undecided(
            SolveStats(run = RunStats(wallMs = 7L)), finite = FiniteRun(Verdict.UNKNOWN, solutions = 0L),
        )

        reportResult(statement, output, ArithmeticPublication(output), clock, statistics = true)

        assertEquals(listOf(RunTimes(parseMs = 30L, totalMs = 40L)), reported)
    }

    @Test
    fun `an undecided open optimization should report best found after a printed solution`() {
        val output = RecordingOutput(SmtLibOutput())
        val publication = ArithmeticPublication(output)
        publication.publish("point", value)

        reportResult(
            ResultStatement(SourceAnswer.Undecided(), SolveStats.EMPTY, optimizes = true),
            output, publication, clock,
        )

        assertEquals(Verdict.BEST_FOUND, output.verdict)
    }

    @Test
    fun `an unbounded objective without a printed point should not be claimed`() {
        val statement = ResultStatement(unbounded, SolveStats.EMPTY, optimizes = true)

        assertEquals(Verdict.UNKNOWN, reported(statement).verdict)
    }

    @Test
    fun `open linear satisfaction should publish a witness without an objective`() {
        val source = SourceAttachment(
            LinearSourceProblem(listOf(LinearSourceVariable("x", true)), emptyList()), ProblemSettings(),
        )
        val invocation = SourceSetup.prepare(SourceSetupRequest(
            source, ExecutionOperation.SATISFY, FiniteEngine.BACKTRACK,
        ))
        assertEquals(SourceExecutionKind.LINEAR, invocation.executionKind)
        val solvable = preparedSourceSolvable(
            invocation, { error("open source is not finite") }, { "point" },
        )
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
