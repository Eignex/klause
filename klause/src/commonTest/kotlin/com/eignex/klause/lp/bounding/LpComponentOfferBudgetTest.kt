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
            work += 5_000L
            budget.observeCheck(session, work)
            assertTrue(budget.claim())
        }
        budget.observeDeferral()
        repeat(63) { check ->
            work += if (check < 32) 10_000L else 10_001L
            assertFalse(budget.observeCheck(session, work))
        }

        assertFalse(budget.claim())
        assertTrue(budget.observeCheck(session, work + 10_001L))
        repeat(65) { assertTrue(budget.claim()) }
    }

    @Test
    fun `a rebound fragment does not finish the preceding deferral window`() {
        val budget = LpComponentOfferBudget()
        val session = Any()
        var work = 0L
        repeat(64) {
            work += 5_000L
            budget.observeCheck(session, work)
            assertTrue(budget.claim())
        }
        budget.observeDeferral()
        repeat(63) {
            work += 15_000L
            assertFalse(budget.observeCheck(session, work))
        }
        budget.resetNativeObservation()

        assertFalse(budget.observeCheck(session, work + 10_000L))
        assertFalse(budget.claim())
    }

    @Test
    fun `a small absolute increase in native work does not restore ordinary funding`() {
        val budget = LpComponentOfferBudget()
        val session = Any()
        var work = 0L
        repeat(64) {
            work += 1_000L
            budget.observeCheck(session, work)
            assertTrue(budget.claim())
        }
        budget.observeDeferral()

        repeat(64) {
            work += 3_000L
            assertFalse(budget.observeCheck(session, work))
        }
        assertFalse(budget.claim())
    }
}
