package com.eignex.klause.cli
import com.eignex.klause.cli.config.CliOptions
import com.eignex.klause.cli.config.RunContext
import com.eignex.klause.util.ExecutionControl
import java.io.File
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class CliReproducibleTest {
    @Test
    fun `reproducible mode should disable presolve elapsed ceiling and decouple presolve work from time limit`() {
        val shortContext = RunContext(CliOptions(reproducible = true, timeLimitMs = 1_000L))
        val longContext = RunContext(CliOptions(reproducible = true, timeLimitMs = 60_000L))

        val shortBudget = assertNotNull(shortContext.presolveBudget)
        val longBudget = assertNotNull(longContext.presolveBudget)
        assertTrue(shortContext.presolveTimeCancellation === ExecutionControl.Never)
        assertEquals(shortBudget.allowance, longBudget.allowance)
        assertNull(shortContext.invocationStop.deadline())
    }

    @Test
    fun `reproducible mode should reject parallel lanes and conflicting reproducible engine param`() {
        val fzn = File.createTempFile("clirepro-err", ".fzn").apply {
            writeText("var 1..3: x;\nconstraint int_lt(x, 3);\nsolve satisfy;\n")
            deleteOnExit()
        }
        var parallelCode = -1
        val parallelErr = captureStderr {
            parallelCode = runCli(arrayOf("--reproducible", "-p", "2", fzn.absolutePath))
        }
        assertEquals(2, parallelCode, parallelErr)
        assertTrue("one core" in parallelErr, parallelErr)

        val conflict = CliOptions(reproducible = true, engineParams = listOf("reproducible=false"))
        assertFailsWith<CliUsageException> { conflict.resolveParams() }
    }
}
