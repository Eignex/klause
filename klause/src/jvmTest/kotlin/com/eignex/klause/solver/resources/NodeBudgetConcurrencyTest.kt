package com.eignex.klause.solver.resources

import kotlin.concurrent.thread
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue

class NodeBudgetConcurrencyTest {
    @Test
    fun `parallel decisions and moves should preserve fractional aggregate prices`() {
        val budget = NodeBudget(900L)

        val workers = List(4) {
            thread {
                repeat(100) {
                    budget.spend()
                    budget.spendMoves(1L)
                }
            }
        }
        workers.forEach { it.join() }

        assertEquals(900L, budget.spent)
        assertTrue(budget.exhausted())
    }
}
