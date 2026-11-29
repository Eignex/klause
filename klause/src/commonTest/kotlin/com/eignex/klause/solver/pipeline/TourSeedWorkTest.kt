package com.eignex.klause.solver.pipeline

import com.eignex.klause.backtrack.NodeBudget
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals

class TourSeedWorkTest {

    @Test
    fun `stops a native completion at its live decision allowance`() {
        val budget = TourSeedWork(ExecutionControl.Never, NodeBudget(400))
        var decisions = 0L

        val stoppedAt = budget.native(decisions = { decisions }) {
            (1L..100L).firstOrNull { count ->
                decisions = count
                budget.stop()
            }
        }

        assertEquals(80L, stoppedAt)
    }
}
