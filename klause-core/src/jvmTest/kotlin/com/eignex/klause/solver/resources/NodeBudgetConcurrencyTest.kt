package com.eignex.klause.solver.resources

import com.eignex.klause.runArms
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue

class NodeBudgetConcurrencyTest {
    @Test
    fun `parallel decisions and moves should preserve fractional aggregate prices`() {
        val budget = NodeBudget(900L)

        runArms {
            repeat(100) {
                budget.spend()
                budget.spendMoves(1L)
            }
        }

        assertEquals(900L, budget.spent)
        assertTrue(budget.exhausted())
    }
}
