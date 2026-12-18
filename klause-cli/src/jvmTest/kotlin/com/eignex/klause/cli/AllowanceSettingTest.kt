package com.eignex.klause.cli
import com.eignex.klause.cli.config.AllowanceSetting
import com.eignex.klause.cli.config.CliOptions
import com.eignex.klause.cli.config.RunContext
import com.eignex.klause.cli.config.extractAllowanceSetting
import com.eignex.klause.cli.driver.SolveCore
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertSame
import kotlin.test.assertTrue

class AllowanceSettingTest {
    @Test
    fun `automatic unlimited and zero settings should remain distinct`() {
        val settings = listOf("auto", "unlimited", "0").map {
            extractAllowanceSetting(listOf("node-limit=$it"), "node-limit").first
        }

        assertIs<AllowanceSetting.Automatic>(settings[0])
        assertIs<AllowanceSetting.Unlimited>(settings[1])
        assertEquals(AllowanceSetting.Remaining(0L), settings[2])
    }

    @Test
    fun `duplicate equal settings should be consumed once`() {
        val params = listOf("node-limit=7", "seed=3", "node-limit=7")

        val (setting, remaining) = extractAllowanceSetting(params, "node-limit")

        assertEquals(AllowanceSetting.Remaining(7L), setting)
        assertEquals(listOf("seed=3"), remaining)
    }

    @Test
    fun `conflicting settings should be rejected`() {
        assertFailsWith<CliUsageException> {
            extractAllowanceSetting(listOf("node-limit=0", "node-limit=unlimited"), "node-limit")
        }
    }

    @Test
    fun `negative remaining allowance should be rejected`() {
        assertFailsWith<CliUsageException> {
            extractAllowanceSetting(listOf("node-limit=-1"), "node-limit")
        }
    }

    @Test
    fun `zero preparation allowance should stop routing and stay exhausted for presolve`() {
        val context = RunContext(CliOptions(engineParams = listOf("presolve-work-limit=0")))

        assertTrue(context.routingCancellation()())
        val (stop, budget) = SolveCore.presolveAllowance(context, ExecutionControl.Never)

        assertTrue(stop())
        assertNotNull(budget)
        assertEquals(0L, budget.remaining())
        assertSame(context.presolveBudget, budget)
        assertTrue(context.params.solverParams.isEmpty())
    }

    @Test
    fun `unlimited preparation work should retain its separate phase deadline`() {
        val context = RunContext(CliOptions(engineParams = listOf("presolve-work-limit=unlimited")))

        val (stop, budget) = SolveCore.presolveAllowance(context, ExecutionControl.Never)

        assertNull(budget)
        assertNotNull(stop.deadline())
    }
}
