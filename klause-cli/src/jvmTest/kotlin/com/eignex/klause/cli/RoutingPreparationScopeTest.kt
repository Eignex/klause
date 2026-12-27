package com.eignex.klause.cli
import com.eignex.klause.cli.config.CliOptions
import com.eignex.klause.cli.config.RunContext
import com.eignex.klause.cli.mode.SmtLibMode
import com.eignex.klause.cli.stats.RunClock
import com.eignex.klause.solver.execution.NativeEvidence
import com.eignex.klause.solver.execution.SourceExecutionRequest
import com.eignex.klause.solver.open.OpenTheoryExecution
import com.eignex.klause.solver.open.OpenTheoryResult
import com.eignex.klause.solver.pipeline.execute
import com.eignex.klause.solver.source.ExecutionOptions
import com.eignex.klause.solver.source.SourceSetup
import com.eignex.klause.util.Cancellation
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue
import kotlin.time.ComparableTimeMark
import kotlin.time.Duration
import kotlin.time.TestTimeSource
import kotlin.time.TimeSource

class RoutingPreparationScopeTest {
    @Test
    fun `closing required admission should stop charging its completed routing ledger`() {
        val context = RunContext(CliOptions(engineParams = listOf("presolve-work-limit=1")))
        val scope = context.routingPreparationCancellation()
        val stop = scope.control
        val budget = assertNotNull(context.presolveBudget)
        stop.charge(2L)
        assertTrue(context.routingCancellation()())
        assertFalse(stop())

        scope.close()
        stop.charge(3L)

        assertEquals(2L, budget.spent())
    }

    @Test
    fun `a completed routing scope should retain the live containing deadline`() {
        var expired = false
        val context = RunContext(deadline = Cancellation { expired })
        val scope = context.routingPreparationCancellation()
        val stop = scope.control
        scope.close()
        assertFalse(stop())

        expired = true

        assertTrue(stop())
    }

    @Test
    fun `failed admission should release its routing meter`() {
        val context = RunContext(CliOptions(engineParams = listOf("presolve-work-limit=1")))
        val scope = context.routingPreparationCancellation()
        val stop = scope.control
        assertNotNull(stop.accounting)

        assertFailsWith<IllegalArgumentException> {
            scope.use { throw IllegalArgumentException("admission failed") }
        }

        assertNull(stop.accounting)
    }

    @Test
    fun `native SMT execution should not debit the completed routing ledger`() {
        val file = sourceFile(
            ".smt2",
            "(declare-const x Int) (declare-const y Int) " +
                "(assert (<= (+ (* 2 x) (* 3 y)) 1)) (check-sat)",
        )
        val context = RunContext(CliOptions(engine = "cp", engineParams = listOf("presolve-work-limit=1")))
        val loaded = SmtLibMode.newSession().load(file.absolutePath, context)
        val invocation = assertNotNull(loaded.sourceInvocation)
        val budget = assertNotNull(context.presolveBudget)
        val preparationWork = budget.spent()
        assertTrue(preparationWork > 0L)

        val execution = SourceSetup.execute(SourceExecutionRequest(invocation, ExecutionOptions()))

        assertNull(execution.work)
        val open = assertIs<NativeEvidence.Open>(execution.evidence)
        assertIs<OpenTheoryResult.Sat>(assertIs<OpenTheoryExecution.Satisfy>(open.execution).result)
        assertEquals(preparationWork, budget.spent())
    }

    @Test
    fun `a prepared SMT invocation should retain its containing stop after admission`() {
        val file = sourceFile(
            ".smt2",
            "(declare-const x Int) (declare-const y Int) " +
                "(assert (<= (+ (* 2 x) (* 3 y)) 1)) (check-sat)",
        )
        var expired = false
        val context = RunContext(CliOptions(engine = "cp"), deadline = Cancellation { expired })
        val loaded = SmtLibMode.newSession().load(file.absolutePath, context)
        val invocation = assertNotNull(loaded.sourceInvocation)
        expired = true

        val execution = SourceSetup.execute(SourceExecutionRequest(invocation, ExecutionOptions()))

        assertNull(execution.work)
        val open = assertIs<NativeEvidence.Open>(execution.evidence)
        assertIs<OpenTheoryResult.Unknown>(assertIs<OpenTheoryExecution.Satisfy>(open.execution).result)
    }

    @Test
    fun `non reproducible routing preparation should amortize deadline polling`() {
        val file = sourceFile(
            ".smt2",
            "(declare-const x (_ BitVec 12)) (declare-const y (_ BitVec 12)) " +
                "(assert (= (bvmul x y) (_ bv35 12))) (check-sat)",
        )
        val clock = TestTimeSource()
        var polls = 0
        val countingSource = object : TimeSource.WithComparableMarks {
            override fun markNow(): ComparableTimeMark = wrap(clock.markNow())

            private fun wrap(mark: ComparableTimeMark): ComparableTimeMark = object : ComparableTimeMark {
                override fun elapsedNow(): Duration {
                    polls++
                    return mark.elapsedNow()
                }
                override fun plus(duration: Duration): ComparableTimeMark = wrap(mark + duration)
                override fun minus(other: ComparableTimeMark): Duration = mark - unwrap(other)
                override fun compareTo(other: ComparableTimeMark): Int = mark.compareTo(unwrap(other))
                override fun equals(other: Any?): Boolean = other is ComparableTimeMark && compareTo(other) == 0
                override fun hashCode(): Int = mark.hashCode()
                private fun unwrap(other: ComparableTimeMark): ComparableTimeMark =
                    if (other === this) mark else clock.markNow()
            }
        }
        val context = RunContext(CliOptions(engine = "cp", timeLimitMs = 10_000L), clock = RunClock(countingSource))

        val loaded = SmtLibMode.newSession().load(file.absolutePath, context)

        assertNotNull(loaded.sourceInvocation)
        assertTrue(polls in 1 until 100, "expected bounded polling during SMT routing, observed $polls polls")
    }
}
