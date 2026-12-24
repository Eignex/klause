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
import com.eignex.klause.formats.smtlib.SmtLib
import com.eignex.klause.ir.LinearSourceProblem
import com.eignex.klause.ir.LinearSourceVariable
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.execution.SourceAnswer
import com.eignex.klause.solver.open.OpenTheoryAssignment
import com.eignex.klause.solver.plan.ExecutionOperation
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.source.PreparedSourceInvocation
import com.eignex.klause.solver.source.SourceAttachment
import com.eignex.klause.solver.source.SourceExecutionKind
import com.eignex.klause.solver.source.SourceSetup
import com.eignex.klause.solver.source.SourceSetupRequest
import com.eignex.klause.solver.source.executionKind
import com.eignex.klause.stats.LocalSearchStats
import com.eignex.klause.stats.LpStats
import com.eignex.klause.stats.PresolveStats
import com.eignex.klause.stats.RunStats
import com.eignex.klause.stats.SolveStats
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNotNull
import kotlin.test.assertNull

class SourceExecutionOutputTest {
    // Records the statistics calls in order and prints nothing.
    private class StatisticsOutput : RecordingOutput(SmtLibOutput()) {
        val calls = mutableListOf<String>()
        var stats: SolveStats? = null

        override fun onStatistics(stats: SolveStats, solveTimeMs: Long, solutions: Long) {
            calls += "statistics"
            this.stats = stats
        }

        override fun onAllowanceStatistics(pairs: List<Pair<String, String>>) {
            calls += pairs.map { it.first }
        }
    }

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

    private fun reported(statement: ResultStatement, clockSpent: Boolean = false): StatisticsOutput {
        val output = StatisticsOutput()
        reportResult(statement, output, ArithmeticPublication(output), statistics = true) { it || clockSpent }
        return output
    }

    private fun prepared(source: SourceAttachment): PreparedSourceInvocation = SourceSetup.prepare(
        SourceSetupRequest(source, ExecutionOperation.SATISFY, FiniteEngine.BACKTRACK),
    )

    private fun openLinearSource() = SourceAttachment(
        LinearSourceProblem(listOf(LinearSourceVariable("x", true)), emptyList()), ProblemSettings(),
    )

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
    fun `a spent clock should count as an exhausted budget only where the route reads it`() {
        val exhausted = listOf(ResultKind.NATIVE_SATISFACTION, ResultKind.LINEAR_SOURCE, ResultKind.OPEN_SATISFACTION)
            .associateWith { reported(undecided(it), clockSpent = true).verdictContext?.budgetExhausted }

        assertEquals(
            mapOf<ResultKind, Boolean?>(
                ResultKind.NATIVE_SATISFACTION to false,
                ResultKind.LINEAR_SOURCE to false,
                ResultKind.OPEN_SATISFACTION to true,
            ),
            exhausted,
        )
    }

    @Test
    fun `an engine timeout should count as an exhausted budget only where the route reads it`() {
        val exhausted = listOf(ResultKind.NATIVE_SATISFACTION, ResultKind.LINEAR_SOURCE, ResultKind.OPEN_SATISFACTION)
            .associateWith { reported(undecided(it, timedOut)).verdictContext?.budgetExhausted }

        assertEquals(
            mapOf<ResultKind, Boolean?>(
                ResultKind.NATIVE_SATISFACTION to false,
                ResultKind.LINEAR_SOURCE to true,
                ResultKind.OPEN_SATISFACTION to true,
            ),
            exhausted,
        )
    }

    @Test
    fun `a stop while the last point is rendered should be named only by a linear optimum`() {
        fun exhausted(kind: ResultKind): Boolean? {
            var rendered = false
            val output = StatisticsOutput()
            val statement = ResultStatement(
                kind, SourceAnswer.Undecided(), SolveStats.EMPTY, optimizes = true,
                publishLastPoint = {
                    rendered = true
                    false
                },
            )
            reportResult(statement, output, ArithmeticPublication(output)) { rendered }
            return output.verdictContext?.budgetExhausted
        }

        assertEquals(true, exhausted(ResultKind.LINEAR_OPTIMIZATION))
        assertEquals(false, exhausted(ResultKind.OPEN_OPTIMIZATION))
    }

    @Test
    fun `open satisfaction should leave an incomplete pool unstated`() {
        assertNull(assertNotNull(reported(undecided(ResultKind.OPEN_SATISFACTION)).verdictContext).completePool)
        assertEquals(false, reported(undecided(ResultKind.OPEN_OPTIMIZATION)).verdictContext?.completePool)
    }

    @Test
    fun `a refuted preparation should state no cause`() {
        val output = reported(ResultStatement(ResultKind.REFUTED, SourceAnswer.Infeasible, SolveStats.EMPTY))

        assertNull(output.verdictContext)
        assertEquals(Verdict.UNSATISFIABLE, output.verdict)
    }

    @Test
    fun `a finite linear source should state a timeout as its only cause`() {
        val stopped = undecided(ResultKind.FINITE_LINEAR_SOURCE, reason = TerminationReason.SearchExhausted)
        val expired = undecided(ResultKind.FINITE_LINEAR_SOURCE, timedOut, TerminationReason.SearchExhausted)

        assertNull(assertNotNull(reported(stopped).verdictContext).terminationReason)
        assertEquals(TerminationReason.Timeout, reported(expired).verdictContext?.terminationReason)
    }

    @Test
    fun `a finite timeout without a recorded reason should be named as an exhausted budget`() {
        val run = FiniteRun(Verdict.UNKNOWN, solutions = 0L, elapsedMs = 0L, recordedReason = null)

        val context = reported(
            undecided(ResultKind.FINITE, timedOut, TerminationReason.Timeout, run),
        ).verdictContext

        assertNull(assertNotNull(context).terminationReason)
        assertEquals(true, context?.budgetExhausted)
    }

    @Test
    fun `an undecided run should forget its streamed points only in an open optimization`() {
        fun verdict(kind: ResultKind): Verdict? {
            val output = StatisticsOutput()
            val publication = ArithmeticPublication(output)
            publication.publish("point", value)
            reportResult(
                ResultStatement(kind, SourceAnswer.Undecided(), SolveStats.EMPTY, optimizes = true),
                output, publication,
            )
            return output.verdict
        }

        assertEquals(Verdict.UNKNOWN, verdict(ResultKind.OPEN_OPTIMIZATION))
        assertEquals(Verdict.BEST_FOUND, verdict(ResultKind.QUADRATIC_OPTIMIZATION))
    }

    @Test
    fun `an unbounded objective without a printed point should be claimed only by a linear optimum`() {
        fun verdict(kind: ResultKind) =
            reported(ResultStatement(kind, unbounded, SolveStats.EMPTY, optimizes = true)).verdict

        assertEquals(Verdict.UNBOUNDED, verdict(ResultKind.LINEAR_OPTIMIZATION))
        assertEquals(Verdict.UNKNOWN, verdict(ResultKind.LINEAR_SOURCE))
    }

    @Test
    fun `a linear source should print its counters before the common statistics`() {
        fun calls(kind: ResultKind) = reported(
            ResultStatement(kind, SourceAnswer.Undecided(), SolveStats.EMPTY, counters = listOf("counter" to "1")),
        ).calls

        assertEquals(listOf("counter", "statistics"), calls(ResultKind.LINEAR_SOURCE))
        assertEquals(listOf("statistics", "counter"), calls(ResultKind.NATIVE_SATISFACTION))
    }

    @Test
    fun `routing work should be counted for an open source and not for a polynomial one`() {
        fun rootBound(kind: ResultKind): Double? {
            val output = StatisticsOutput()
            reportResult(
                undecided(kind), output, ArithmeticPublication(output), statistics = true,
                routingLpStats = LpStats(rootBound = 5.0),
            )
            return output.stats?.lp?.rootBound
        }

        assertEquals(5.0, rootBound(ResultKind.OPEN_SATISFACTION))
        assertEquals(Double.NaN, rootBound(ResultKind.NATIVE_SATISFACTION))
    }

    @Test
    fun `an unbound linear source should print no presolve statistics`() {
        fun presolve(kind: ResultKind) = reported(
            ResultStatement(kind, SourceAnswer.Undecided(), SolveStats.EMPTY, preparation = PresolveStats()),
        ).stats?.presolve

        assertNull(presolve(ResultKind.UNBOUND_LINEAR_SOURCE))
        assertNotNull(presolve(ResultKind.DECLINED))
    }

    @Test
    fun `an incumbent objective in source units should replace the one the engine recorded`() {
        val engine = SolveStats(ls = LocalSearchStats(incumbentObjective = -7.0))
        fun incumbent(source: Double?) = reported(
            ResultStatement(ResultKind.FINITE, SourceAnswer.Undecided(), engine, incumbentObjective = source,
                finite = FiniteRun(Verdict.UNKNOWN, 0L, 0L, null)),
        ).stats?.ls?.incumbentObjective

        assertEquals(7.0, incumbent(7.0))
        assertEquals(-7.0, incumbent(null))
    }

    @Test
    fun `a verbose run should log its preparation work only for an open linear source`() {
        val polynomial = SourceAttachment(
            SmtLib.parse("(set-logic QF_NRA) (declare-const x Real) (assert (> (* x x) 2))"), ProblemSettings(),
        )
        fun logged(source: SourceAttachment): Boolean {
            val lines = mutableListOf<String>()
            val context = RunContext(CliOptions(engine = "cp", verbose = true), diagnostic = { lines += it })
            val solvable = preparedSourceSolvable(
                prepared(source), { error("open source is not finite") }, { "point" },
            )
            captureStdout { SolveCore.solve(solvable, context, StatisticsOutput()) }
            return lines.any { "presolve" in it }
        }

        assertEquals(true, logged(openLinearSource()))
        assertEquals(false, logged(polynomial))
    }

    @Test
    fun `open linear satisfaction should publish a witness without an objective`() {
        val invocation = prepared(openLinearSource())
        assertEquals(SourceExecutionKind.LINEAR, invocation.executionKind)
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
