package com.eignex.klause.simplex.exact

import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith

class ExactContinuationBudgetTest {
    @Test
    fun `a declined charge retains all accounting at its accepted prefix`() {
        val reasons = listOf(
            ContinuationDecline.CANCELLED,
            ContinuationDecline.WORK,
            ContinuationDecline.ALLOCATION,
        )
        for (reason in reasons) {
            var cancelled = false
            val limits = ExactContinuationLimits(
                maxWork = if (reason == ContinuationDecline.WORK) 2L else 100L,
                maxAllocation = if (reason == ContinuationDecline.ALLOCATION) 3L else 100L,
            )
            val budget = ContinuationBudget(limits, ExecutionControl { cancelled })
            budget.step(units = 2L, bytes = 3L)
            budget.phase = ContinuationPhase.VERIFY
            cancelled = reason == ContinuationDecline.CANCELLED

            val stopped = assertFailsWith<ContinuationStop> { budget.step(units = 1L, bytes = 1L) }

            assertEquals(reason, stopped.reason)
            assertEquals(2L, budget.work)
            assertEquals(3L, budget.allocation)
            assertEquals(mapOf(ContinuationPhase.INPUT to 2L), budget.workByPhase)
            assertEquals(mapOf(ContinuationPhase.INPUT to 3L), budget.allocationByPhase)
        }
    }
}
