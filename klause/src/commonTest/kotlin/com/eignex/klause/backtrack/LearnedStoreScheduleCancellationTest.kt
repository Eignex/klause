package com.eignex.klause.backtrack

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.propagation.clauseSession
import com.eignex.klause.propagation.maintainCapWindow
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.withBoundedPolling
import kotlin.test.Test
import kotlin.test.assertFalse
import kotlin.test.assertTrue

class LearnedStoreScheduleCancellationTest {
    @Test
    fun `a productive native cap window should stop and resume on the next turn`() {
        val session = clauseSession(4, Clause(intArrayOf(4, 6)), nativeSat = true)
        repeat(2048) { session.addLearnedClause(Clause(intArrayOf(0, 2)), 2) }
        val schedule = LearnedStoreSchedule()
        var polls = 0
        val params = BacktrackParams(randomSeed = 0L, maxLearnedClauses = 100,
            cancellation = ExecutionControl { ++polls == 2 }.withBoundedPolling())
        schedule.run(session, params, false, 0L)

        schedule.run(session, params, false, 1_000_000L)

        assertTrue(session.learnedCapWindowPending)
        schedule.run(session, params, false, 1_000_000L)
        assertFalse(session.learnedCapWindowPending)
        assertTrue(session.learnedCapPasses > 0L)
    }

    @Test
    fun `a productive metadata sweep should leave the remaining rows for the next turn`() {
        val session = clauseSession(4, Clause(intArrayOf(4, 6)), nativeSat = false)
        repeat(1024) { session.addLearnedClause(Clause(intArrayOf(0, 2)), 9) }
        val schedule = LearnedStoreSchedule()
        var polls = 0
        val params = BacktrackParams(randomSeed = 0L, maxLearnedClauses = 2048,
            cancellation = ExecutionControl { ++polls == 2 }.withBoundedPolling())
        schedule.run(session, params, false, 0L)
        session.maintainCapWindow(0, Long.MAX_VALUE, Long.MAX_VALUE, { false }) { false }

        schedule.run(session, params, false, 0L)

        assertTrue(session.explanationState.learned.store.hasRetiredRows)
        schedule.run(session, params, false, 0L)
        assertFalse(session.explanationState.learned.store.hasRetiredRows)
    }
}
