package com.eignex.klause.cli
import com.eignex.klause.cli.config.CliOptions
import com.eignex.klause.cli.config.RunContext
import com.eignex.klause.cli.driver.FiniteRun
import com.eignex.klause.cli.driver.ResultKind
import com.eignex.klause.cli.driver.ResultStatement
import com.eignex.klause.cli.driver.SolveCore
import com.eignex.klause.cli.driver.preparedSourceSolvable
import com.eignex.klause.cli.driver.reportResult
import com.eignex.klause.cli.mode.SmtLibOutput
import com.eignex.klause.cli.output.ArithmeticPublication
import com.eignex.klause.cli.output.Verdict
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
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.time.Duration.Companion.milliseconds
import kotlin.time.TestTimeSource

class SourceExecutionOutputTest {
    private val started = TestTimeSource().markNow()
    private val timedOut = SolveStats(run = RunStats(timedOut = true))
    private val value = SourceValue.Rational(BigFraction.ONE)
    private val unbounded = SourceAnswer.Unbounded(
        OpenTheoryAssignment.Sampled(Sample(booleanArrayOf(), longArrayOf())), value,
    )

    private fun undecided(
        kind: ResultKind,
        stats: SolveStats = SolveStats.EMPTY,
        reason: TerminationReason? = null,
        finite: FiniteRun? = null,
    ) = ResultStatement(kind, SourceAnswer.Undecided(), stats, reason, completePool = false, finite = finite)

    private fun reported(statement: ResultStatement): RecordingOutput {
        val output = RecordingOutput(SmtLibOutput())
        reportResult(statement, output, ArithmeticPublication(output), started)
        return output
    }

    @Test
    fun `native source refutations should retain their verdict without a complete pool`() {
        val statement = ResultStatement(
            ResultKind.NATIVE_SATISFACTION, SourceAnswer.Infeasible, SolveStats.EMPTY, completePool = false,
        )

        val output = reported(statement)

        assertEquals(Verdict.UNSATISFIABLE, output.verdict)
        assertEquals(false, output.verdictContext?.completePool)
        assertEquals(null, output.verdictContext?.terminationReason)
    }

    @Test
    fun `native incomplete satisfaction should retain its stop reason`() {
        val output = reported(
            undecided(ResultKind.NATIVE_SATISFACTION, reason = TerminationReason.BudgetExhausted),
        )

        assertEquals(Verdict.UNKNOWN, output.verdict)
        assertEquals(TerminationReason.BudgetExhausted, output.verdictContext?.terminationReason)
    }

    @Test
    fun `a finite linear source should state its recorded stop reason`() {
        val output = reported(
            undecided(ResultKind.FINITE_LINEAR_SOURCE, reason = TerminationReason.BudgetExhausted),
        )

        assertEquals(Verdict.UNKNOWN, output.verdict)
        assertEquals(TerminationReason.BudgetExhausted, output.verdictContext?.terminationReason)
    }

    @Test
    fun `a finite timeout without a recorded reason should be named as an exhausted budget`() {
        val run = FiniteRun(Verdict.UNKNOWN, solutions = 0L, recordedReason = null)

        val context = reported(
            undecided(ResultKind.FINITE, timedOut, TerminationReason.Timeout, run),
        ).verdictContext

        assertNull(assertNotNull(context).terminationReason)
        assertEquals(true, context?.budgetExhausted)
    }

    @Test
    fun `the solve time should count from the start of the run and not from the engine clock`() {
        val clock = TestTimeSource()
        val started = clock.markNow()
        val times = mutableListOf<Long>()
        val output = object : RecordingOutput(SmtLibOutput()) {
            override fun onStatistics(stats: SolveStats, solveTimeMs: Long, solutions: Long) {
                times += solveTimeMs
            }
        }
        val statement = undecided(
            ResultKind.FINITE, SolveStats(run = RunStats(wallMs = 7L)),
            finite = FiniteRun(Verdict.UNKNOWN, solutions = 0L, recordedReason = null),
        )
        clock += 40.milliseconds

        reportResult(statement, output, ArithmeticPublication(output), started, statistics = true)

        assertEquals(listOf(40L), times)
    }

    @Test
    fun `an undecided open optimization should report best found after a printed solution`() {
        val output = RecordingOutput(SmtLibOutput())
        val publication = ArithmeticPublication(output)
        publication.publish("point", value)

        reportResult(
            ResultStatement(
                ResultKind.OPEN_OPTIMIZATION, SourceAnswer.Undecided(), SolveStats.EMPTY, optimizes = true,
            ),
            output, publication, started,
        )

        assertEquals(Verdict.BEST_FOUND, output.verdict)
    }

    @Test
    fun `an unbounded objective without a printed point should be claimed only by a linear optimum`() {
        fun verdict(kind: ResultKind) =
            reported(ResultStatement(kind, unbounded, SolveStats.EMPTY, optimizes = true)).verdict

        assertEquals(Verdict.UNBOUNDED, verdict(ResultKind.LINEAR_OPTIMIZATION))
        assertEquals(Verdict.UNKNOWN, verdict(ResultKind.LINEAR_SOURCE))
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
            invocation, { error("open source is not finite") }, { "point" }, started,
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
