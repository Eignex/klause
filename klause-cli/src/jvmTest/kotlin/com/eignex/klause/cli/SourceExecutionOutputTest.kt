package com.eignex.klause.cli
import com.eignex.klause.cli.config.CliOptions
import com.eignex.klause.cli.config.RunContext
import com.eignex.klause.cli.driver.SolveCore
import com.eignex.klause.cli.driver.SourceReport
import com.eignex.klause.cli.driver.preparedSourceSolvable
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

    private fun reported(
        answer: SourceAnswer,
        reason: TerminationReason? = null,
        optimizes: Boolean = false,
    ): RecordingOutput {
        val output = RecordingOutput()
        val report = SourceReport(output, clock)
        report.context(SolveStats.EMPTY, reason, completePool = false)
        report.complete(answer, optimizes)
        return output
    }

    @Test
    fun `native source refutations should retain their verdict without a complete pool`() {
        val output = reported(SourceAnswer.Infeasible)

        assertEquals(Verdict.UNSATISFIABLE, output.verdict)
        assertEquals(false, output.verdictContext?.completePool)
        assertEquals(null, output.verdictContext?.terminationReason)
    }

    @Test
    fun `native incomplete satisfaction should retain its stop reason`() {
        val output = reported(SourceAnswer.Undecided(), TerminationReason.BudgetExhausted)

        assertEquals(Verdict.UNKNOWN, output.verdict)
        assertEquals(TerminationReason.BudgetExhausted, output.verdictContext?.terminationReason)
    }

    @Test
    fun `the reported times should come from the clock of the run and not from the engine clock`() {
        val clock = scriptedClock(0L, 30L, 40L).apply { sourceRead() }
        val reported = mutableListOf<RunTimes>()
        val output = object : RecordingOutput() {
            override fun onStatistics(stats: SolveStats, times: RunTimes, solutions: Long) {
                reported += times
            }
        }
        val report = SourceReport(output, clock, statistics = true)

        report.reportStatistics(SolveStats(run = RunStats(wallMs = 7L)), solutions = 0L)

        assertEquals(listOf(RunTimes(parseMs = 30L, totalMs = 40L)), reported)
    }

    @Test
    fun `an undecided open optimization should report best found after a printed solution`() {
        val output = RecordingOutput()
        val report = SourceReport(output, clock)
        report.publication.publish("point", value)

        report.complete(SourceAnswer.Undecided(), optimizes = true)

        assertEquals(Verdict.BEST_FOUND, output.verdict)
    }

    @Test
    fun `an unbounded objective without a printed point should not be claimed`() {
        assertEquals(Verdict.UNKNOWN, reported(unbounded, optimizes = true).verdict)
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
        val output = object : RecordingOutput() {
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
