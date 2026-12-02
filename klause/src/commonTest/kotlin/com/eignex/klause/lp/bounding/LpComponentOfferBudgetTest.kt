package com.eignex.klause.lp.bounding

import kotlin.test.Test
import kotlin.test.assertFalse
import kotlin.test.assertTrue

class LpComponentOfferBudgetTest {
    @Test
    fun `a spent offer is replenished only by successive node checks`() {
        val budget = LpComponentOfferBudget()
        val session = Any()
        repeat(64) { assertTrue(budget.claim()) }
        repeat(255) { budget.observeCheck(session, 0L) }

        assertFalse(budget.claim())
        budget.observeCheck(session, 0L)
        assertTrue(budget.claim())
        assertFalse(budget.claim())
    }

    @Test
    fun `costly native propagation during deferral restores ordinary funding`() {
        val budget = LpComponentOfferBudget()
        val session = Any()
        var work = 0L
        budget.observeCheck(session, work)
        repeat(64) {
            work += 10L
            budget.observeCheck(session, work)
            assertTrue(budget.claim())
        }
        budget.observeDeferral()
        repeat(63) { check ->
            work += if (check < 32) 20L else 21L
            assertFalse(budget.observeCheck(session, work))
        }

        assertFalse(budget.claim())
        assertTrue(budget.observeCheck(session, work + 21L))
        repeat(65) { assertTrue(budget.claim()) }
    }

    @Test
    fun `a rebound fragment does not finish the preceding deferral window`() {
        val budget = LpComponentOfferBudget()
        val session = Any()
        var work = 0L
        repeat(64) {
            work += 10L
            budget.observeCheck(session, work)
            assertTrue(budget.claim())
        }
        budget.observeDeferral()
        repeat(63) {
            work += 30L
            assertFalse(budget.observeCheck(session, work))
        }
        budget.resetNativeObservation()

        assertFalse(budget.observeCheck(session, work + 10_000L))
        assertFalse(budget.claim())
    }
}
