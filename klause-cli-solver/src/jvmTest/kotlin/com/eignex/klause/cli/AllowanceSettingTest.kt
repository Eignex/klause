package com.eignex.klause.cli
import com.eignex.klause.cli.config.AllowanceSetting
import com.eignex.klause.cli.config.CliOptions
import com.eignex.klause.cli.config.RunContext
import com.eignex.klause.cli.config.params
import com.eignex.klause.cli.config.presolveBudget
import com.eignex.klause.cli.config.resolveParams
import com.eignex.klause.cli.config.routingCancellation
import com.eignex.klause.cli.driver.SolveCore
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNull
import kotlin.test.assertSame
import kotlin.test.assertTrue

class AllowanceSettingTest {
    @Test
    fun `automatic unlimited and zero settings should remain distinct`() {
        val settings = listOf("auto", "unlimited", "0").map {
            CliOptions(engineParams = listOf("node-limit=$it")).resolveParams().nodeLimit
        }

        assertIs<AllowanceSetting.Automatic>(settings[0])
        assertIs<AllowanceSetting.Unlimited>(settings[1])
        assertEquals(AllowanceSetting.Remaining(0L), settings[2])
    }

    @Test
    fun `duplicate equal settings should be consumed once`() {
        val params = listOf("node-limit=7", "seed=3", "node-limit=7")

        val resolved = CliOptions(engineParams = params).resolveParams()

        assertEquals(AllowanceSetting.Remaining(7L), resolved.nodeLimit)
        assertEquals(listOf("seed=3"), resolved.solverParams)
    }

    @Test
    fun `conflicting settings should be rejected`() {
        assertFailsWith<CliUsageException> {
            CliOptions(engineParams = listOf("node-limit=0", "node-limit=unlimited")).resolveParams()
        }
    }

    @Test
    fun `zero preparation allowance should stop routing and stay exhausted for presolve`() {
        val context = RunContext(CliOptions(engineParams = listOf("presolve-work-limit=0")))

        assertTrue(context.routingCancellation()())
        val (stop, budget) = SolveCore.presolveAllowance(context, ExecutionControl.Never)

        assertTrue(stop())
        assertTrue(budget.isBounded)
        assertEquals(0L, budget.remaining())
        assertSame(context.presolveBudget, budget)
        assertTrue(context.params.solverParams.isEmpty())
    }

    @Test
    fun `unlimited preparation work should leave the outer ceiling unbounded without adding a phase deadline`() {
        val context = RunContext(CliOptions(engineParams = listOf("presolve-work-limit=unlimited")))

        val (stop, budget) = SolveCore.presolveAllowance(context, ExecutionControl.Never)

        assertFalse(budget.isBounded)
        assertFalse(budget.enforceTierWorkLimits)
        assertFalse(stop())
        assertNull(stop.deadline())
    }
}
