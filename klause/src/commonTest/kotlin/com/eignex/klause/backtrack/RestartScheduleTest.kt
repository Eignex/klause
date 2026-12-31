package com.eignex.klause.backtrack

import kotlin.test.Test
import kotlin.test.assertFalse
import kotlin.test.assertTrue

class RestartScheduleTest {
    @Test
    fun `luby restart budget should follow the Luby sequence`() {
        // Base 1 so the per-run budget equals luby(run): 1,1,2,1,1,2,4,...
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
}
