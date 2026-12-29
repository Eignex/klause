package com.eignex.klause.cli
import com.eignex.klause.cli.config.CliKnobs
import com.eignex.klause.cli.config.CliOptions
import com.eignex.klause.cli.config.RunContext
import com.eignex.klause.cli.driver.SolveCore
import com.eignex.klause.cli.mode.SmtLibMode
import com.eignex.klause.cli.stats.RunClock
import com.eignex.klause.formats.smtlib.SmtLib
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.solver.execution.NativeEvidence
import com.eignex.klause.solver.execution.SourceExecutionRequest
import com.eignex.klause.solver.open.OpenTheoryExecution
import com.eignex.klause.solver.open.OpenTheoryResult
import com.eignex.klause.solver.pipeline.execute
import com.eignex.klause.solver.source.DeferredSourceOutcome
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
import kotlin.time.AbstractLongTimeSource
import kotlin.time.Duration.Companion.milliseconds
import kotlin.time.DurationUnit
import kotlin.time.TestTimeSource

class RunContextTest {
    @Test
    fun `preparing a query should poll an inherited clock less often than an explicit stop`() {
        var reads = 0
        val time = object : AbstractLongTimeSource(DurationUnit.MILLISECONDS) {
            override fun read(): Long {
                reads++
                return 0L
            }
        }
        val options = CliOptions(timeLimitMs = 100L)
        val deadline = RunContext(options, clock = RunClock(time)).invocationDeadline
        val document = SmtLib.parse("(declare-const x Real) (assert (= x 1)) (check-sat)")
        fun prepare(stop: Cancellation): Int {
            val query = RunContext(options, clock = RunClock(time), deadline = stop)
            return query.routingPreparationCancellation().use { scope ->
                reads = 0
                assertIs<DeferredSourceOutcome.Ready>(document.prepare(ProblemSettings(), scope.control))
                reads
            }
        }

        val inherited = prepare(deadline)
        val explicit = prepare(Cancellation { deadline() })

        assertTrue(inherited > 0 && inherited < explicit)
    }

    @Test
    fun `a later query should spend only the remaining invocation time on preparation`() {
        val time = TestTimeSource()
        val options = CliOptions(timeLimitMs = 100L)
        val invocation = RunContext(options, clock = RunClock(time))
        time += 80.milliseconds
        val query = RunContext(options, clock = RunClock(time), deadline = invocation.invocationDeadline)

        query.routingPreparationCancellation().use { scope ->
            time += 19.milliseconds
            assertFalse(scope.control())
            time += 1.milliseconds
            assertTrue(scope.control())
        }
    }

    @Test
    fun `presolve should get its full time after optional routing expires`() {
        withSystemProperties(CliKnobs.presolveBudgetMs to "100") {
            val time = TestTimeSource()
            val context = RunContext(
                CliOptions(timeLimitMs = 1_000L), clock = RunClock(time), phaseTimeSource = time,
            )
            context.routingPreparationCancellation().use { scope ->
                scope.control.charge(1L)
                time += 120.milliseconds
                assertTrue(context.routingCancellation()())
                assertFalse(scope.control())
            }

            val (stop, _) = SolveCore.presolveAllowance(context, context.invocationStop)

            time += 99.milliseconds
            assertFalse(stop())
            time += 1.milliseconds
            assertTrue(stop())
            assertFalse(context.invocationStop())
        }
    }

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
}
