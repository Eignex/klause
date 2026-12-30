package com.eignex.klause.theory.qflra

import com.eignex.klause.solver.search.SearchSession
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertTrue

class DifferenceGuardStopTest {
    @Test
    fun `an unmetered scan stops before the next cancellation poll`() {
        val operation = LinearOperationCancellation({ ExecutionControl.Never }) { true }
        operation.begin()
        val guard = DifferenceGuardStop(SearchSession(emptyList()), operation)

        val next = guard.advanceUnmetered(0, DIFFERENCE_GUARD_POLL_INTERVAL) { true }

        assertTrue(next in 1 until DIFFERENCE_GUARD_POLL_INTERVAL)
        assertTrue(guard.isCancelled())
    }

    @Test
    fun `the first rejected entry still needs its own checkpoint`() {
        val operation = LinearOperationCancellation({ ExecutionControl.Never }) { true }
        operation.begin()
        val guard = DifferenceGuardStop(SearchSession(emptyList()), operation)

        val next = guard.advanceUnmetered(7, 12) { it != 9 }

        assertEquals(9, next)
        repeat(DIFFERENCE_GUARD_POLL_INTERVAL - 3) { assertFalse(guard.isCancelled()) }
        assertTrue(guard.isCancelled())
    }
}
