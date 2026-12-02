package com.eignex.klause.lp.bounding

import kotlin.test.Test
import kotlin.test.assertFalse
import kotlin.test.assertTrue

class LpComponentOfferBudgetTest {
    @Test
    fun `a spent offer is replenished only by successive node checks`() {
        val budget = LpComponentOfferBudget()
        repeat(64) { assertTrue(budget.claim()) }
        repeat(255) { budget.observeCheck() }

        assertFalse(budget.claim())
        budget.observeCheck()
        assertTrue(budget.claim())
        assertFalse(budget.claim())
    }
}
