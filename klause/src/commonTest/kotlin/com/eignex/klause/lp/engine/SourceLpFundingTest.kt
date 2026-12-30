package com.eignex.klause.lp.engine

import com.eignex.klause.lp.SourceLpBudget
import com.eignex.klause.lp.SparseSourceLpPolicy
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertTrue

class SourceLpFundingTest {
    @Test
    fun `query lifetimes should use remaining cumulative funding rather than a slice grant`() {
        val funding = SourceLpFunding(600_000_000L, 100L)
        funding.grant(20_000_000L)
        funding.charge(10_000_000L)

        val unboundedIterations = SparseSourceLpPolicy().funded(funding.remainingWork)
        val scaled = SparseSourceLpPolicy(floating = LpFloatAllowance(150_000_000L, 1024))
            .funded(funding.remainingWork)

        assertEquals(590_000_000L, unboundedIterations.work)
        assertEquals(0, unboundedIterations.iterations)
        assertEquals(590_000_000L, scaled.work)
        assertEquals(4096, scaled.iterations)
        assertEquals(10_000_000L, funding.availableWork)
    }

    @Test
    fun `all numerical and certificate stages should debit the same cumulative allowance`() {
        val funding = SourceLpFunding(20, 100)
        val budget = SourceLpBudget(funding = funding)
        funding.grant(20)

        budget.observe(preparation = 1, floatWork = 2, continuation = 3, refinement = 4,
            boundCertification = 5, conflictCertification = 6)

        assertEquals(21L, funding.spent)
        assertTrue(funding.exhausted)
    }

    @Test
    fun `a spent grant pauses without exhausting the containing allowance`() {
        val funding = SourceLpFunding(10, 10)
        funding.grant(3)

        funding.charge(4)

        assertTrue(funding.paused)
        assertFalse(funding.exhausted)
        funding.grant(3)
        assertFalse(funding.paused)
        assertEquals(4L, funding.spent)
    }

    @Test
    fun `grants cannot renew cumulative work or allocation`() {
        for (allocation in listOf(false, true)) {
            val funding = SourceLpFunding(10, 10)
            funding.grant(100)
            funding.charge(if (allocation) 1 else 11, if (allocation) 11 else 0)

            funding.grant(100)

            assertTrue(funding.exhausted)
            assertTrue(funding.paused)
        }
    }
}
