package com.eignex.klause.cli
import com.eignex.klause.cli.config.CliOptions
import com.eignex.klause.cli.config.RunContext
import com.eignex.klause.cli.config.presolveBudget
import com.eignex.klause.cli.config.resolveParams
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertNull
import kotlin.test.assertTrue

class CliReproducibleTest {
    @Test
    fun `reproducible mode should keep presolve work decoupled from time limit`() {
        val shortContext = RunContext(CliOptions(reproducible = true, timeLimitMs = 1_000L))
        val longContext = RunContext(CliOptions(reproducible = true, timeLimitMs = 60_000L))

        val shortBudget = shortContext.presolveBudget
        val longBudget = longContext.presolveBudget
        assertFalse(shortBudget.isBounded)
        assertFalse(longBudget.isBounded)
        assertEquals(shortBudget.allowance, longBudget.allowance)
        assertNull(shortContext.invocationStop.deadline())
        for (alias in listOf("true", "1", "on", "yes")) {
            val viaParam = RunContext(CliOptions(engineParams = listOf("reproducible=$alias"), timeLimitMs = 1_000L))
            assertTrue(viaParam.reproducible, alias)
            assertNull(viaParam.invocationStop.deadline(), alias)
        }
    }

    @Test
    fun `reproducible mode should reject parallel lanes and conflicting reproducible engine param`() {
        val fzn = sourceFile(".fzn", "var 1..3: x;\nconstraint int_lt(x, 3);\nsolve satisfy;\n")
        val parallelErr = refusedCli("--reproducible", "-p", "2", fzn.absolutePath)
        assertTrue("one core" in parallelErr, parallelErr)

        val conflict = CliOptions(reproducible = true, engineParams = listOf("reproducible=false"))
        assertFailsWith<CliUsageException> { conflict.resolveParams() }
    }
}
