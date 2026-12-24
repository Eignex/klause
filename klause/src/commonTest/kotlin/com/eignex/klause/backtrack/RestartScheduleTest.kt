package com.eignex.klause.backtrack

import com.eignex.klause.backtrack.selector.IndomainMin
import com.eignex.klause.backtrack.selector.InputOrder
import com.eignex.klause.factor.bool.Cardinality
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.bake
import com.eignex.klause.result.SolveResult
import kotlin.test.Test
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertTrue

class RestartScheduleTest {
    @Test
    fun `luby restart budget should follow the Luby sequence`() {
        // Base 1 so the per-run budget equals lubyN(run): 1,1,2,1,1,2,4,...
        val restart = RestartSchedule.from(BacktrackParams(randomSeed = 0L, lubyRestartBase = 1L))
        val expected = longArrayOf(1, 1, 2, 1, 1, 2, 4, 1, 1, 2, 1, 1, 2, 4, 8)
        for (budget in expected) {
            restart.beginRun()
            assertFalse(restart.shouldRestart(budget - 1), "should not restart below the run budget $budget")
            assertTrue(restart.shouldRestart(budget), "should restart once the run budget $budget is reached")
            restart.onRestart()
        }
    }

    @Test
    fun `luby budget should scale with the restart base`() {
        val restart = RestartSchedule.from(BacktrackParams(randomSeed = 0L, lubyRestartBase = 10L))
        restart.beginRun()
        assertFalse(restart.shouldRestart(9))
        assertTrue(restart.shouldRestart(10))
    }

    @Test
    fun `large positive luby units should saturate the restart budget`() {
        val restart = RestartSchedule.from(BacktrackParams(randomSeed = 0L, lubyRestartBase = Long.MAX_VALUE))
        repeat(3) {
            restart.beginRun()
            assertFalse(restart.shouldRestart(Long.MAX_VALUE - 1))
            assertTrue(restart.shouldRestart(Long.MAX_VALUE))
            restart.onRestart()
        }
    }

    @Test
    fun `adaptive restart should leave the per-run budget unbounded`() {
        val restart = RestartSchedule.from(BacktrackParams(randomSeed = 0L, adaptiveRestart = true))
        restart.beginRun()
        assertFalse(restart.shouldRestart(Long.MAX_VALUE - 1))
    }

    @Test
    fun `run without a schedule should be unbounded`() {
        val restart = RestartSchedule.from(BacktrackParams(randomSeed = 0L))
        restart.beginRun()
        assertFalse(restart.shouldRestart(1_000_000L))
    }

    @Test
    fun `unit Luby base should still find sat within the decision budget`() {
        val factor = Cardinality.exactlyOne(
            intArrayOf(
                Lit.make(0, true),
                Lit.make(1, true),
                Lit.make(2, true),
                Lit.make(3, true),
            ),
        )
        val problem = Problem(4, 0, emptyArray(), listOf(factor))
        val params = BacktrackParams(
            randomSeed = 0L,
            lubyRestartBase = 1L,
            maxDecisions = 200L,
            variableSelector = InputOrder,
            valueSelector = IndomainMin,
        )
        val r = BacktrackSolver(problem.bake()).solve(params)
        assertIs<SolveResult.Sat>(r)
    }
}
