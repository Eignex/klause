package com.eignex.klause.bound

import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue

class BoundWorkFundingTest {

    @Test
    fun `work funding should double grant after incomplete checks until work fits and adapt back down`() {
        val funding = BoundWorkFunding(workPerCheck = 100L)

        // First check runs with one node's credit and runs out before finishing.
        assertEquals(100L, funding.observeCheck())
        funding.recordOutcome(spent = 100L, completed = false)

        // Next check waits while credit rebuilds to the doubled grant of 200.
        assertEquals(0L, funding.observeCheck())
        val granted = funding.observeCheck()
        assertEquals(200L, granted)
        funding.recordOutcome(spent = 180L, completed = true)

        // Subsequent check waits for credit to cover the observed 180-unit cost.
        assertEquals(0L, funding.observeCheck())
        assertTrue(funding.observeCheck() >= 180L)
        // Once domains narrow and a check finishes cheaply, cadence returns to every check.
        funding.recordOutcome(spent = 20L, completed = true)
        assertTrue(funding.observeCheck() >= 100L)
    }
}
