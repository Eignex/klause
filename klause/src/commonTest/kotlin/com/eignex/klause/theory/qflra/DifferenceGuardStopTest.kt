package com.eignex.klause.theory.qflra

import com.eignex.klause.solver.search.SearchSession
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue

class DifferenceGuardStopTest {
    @Test
    fun `consuming unmetered steps lands on the exact cancellation poll boundary`() {
        val operation = LinearOperationCancellation({ ExecutionControl.Never }) { true }
        operation.begin()
        val guard = DifferenceGuardStop(SearchSession(emptyList()), operation)

        val steps = guard.unmeteredSteps()
        assertEquals(DIFFERENCE_GUARD_POLL_INTERVAL - 1, steps)
        guard.consumeUnmeteredSteps(steps)

        assertEquals(0, guard.unmeteredSteps())
        assertTrue(guard.isCancelled())
    }
}
