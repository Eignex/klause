package com.eignex.klause.cli
import com.eignex.klause.cli.config.CliOptions
import com.eignex.klause.cli.config.RunContext
import com.eignex.klause.cli.mode.SmtLibMode
import com.eignex.klause.solver.pipeline.OpenTheoryExecution
import com.eignex.klause.solver.pipeline.OpenTheoryResult
import com.eignex.klause.solver.pipeline.SourceExecutionRequest
import com.eignex.klause.solver.pipeline.SourceExecutionResult
import com.eignex.klause.solver.pipeline.SourceSetup
import com.eignex.klause.solver.pipeline.execute
import com.eignex.klause.util.Cancellation
import java.io.File
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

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
        val file = File.createTempFile("routing-native-ledger", ".smt2").apply {
            writeText(
                "(declare-const x Int) (declare-const y Int) " +
                    "(assert (<= (+ (* 2 x) (* 3 y)) 1)) (check-sat)",
            )
        }
        val context = RunContext(CliOptions(engine = "cp", engineParams = listOf("presolve-work-limit=1")))
        val loaded = try {
            SmtLibMode.newSession().load(file.absolutePath, context)
        } finally {
            file.delete()
        }
        val invocation = assertNotNull(loaded.sourceInvocation)
        val budget = assertNotNull(context.presolveBudget)
        val preparationWork = budget.spent()
        assertTrue(preparationWork > 0L)

        val execution = assertIs<SourceExecutionResult.Linear>(
            SourceSetup.execute(SourceExecutionRequest(invocation)),
        )

        assertIs<OpenTheoryResult.Sat>(assertIs<OpenTheoryExecution.Satisfy>(execution.result).result)
        assertEquals(preparationWork, budget.spent())
    }

    @Test
    fun `a prepared SMT invocation should retain its containing stop after admission`() {
        val file = File.createTempFile("routing-native-deadline", ".smt2").apply {
            writeText(
                "(declare-const x Int) (declare-const y Int) " +
                    "(assert (<= (+ (* 2 x) (* 3 y)) 1)) (check-sat)",
            )
        }
        var expired = false
        val context = RunContext(CliOptions(engine = "cp"), deadline = Cancellation { expired })
        val loaded = try {
            SmtLibMode.newSession().load(file.absolutePath, context)
        } finally {
            file.delete()
        }
        val invocation = assertNotNull(loaded.sourceInvocation)
        expired = true

        val execution = assertIs<SourceExecutionResult.Linear>(
            SourceSetup.execute(SourceExecutionRequest(invocation)),
        )

        assertIs<OpenTheoryResult.Unknown>(assertIs<OpenTheoryExecution.Satisfy>(execution.result).result)
    }
}
