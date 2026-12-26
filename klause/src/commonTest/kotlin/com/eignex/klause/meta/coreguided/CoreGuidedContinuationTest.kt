package com.eignex.klause.meta.coreguided

import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.bigIntOf
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertTrue

class CoreGuidedContinuationTest {
    @Test
    fun `productive cores should fund bounded caller time even with wide gaps or short remainders`() {
        for ((incumbent, remaining, expectedLimit) in listOf(
            Triple(2.0, 40_000L, 30_500L),
            Triple(40.0, 6_000L, 5_000L),
            Triple(Double.POSITIVE_INFINITY, 4_000L, 3_500L),
            Triple(null, 4_000L, 3_500L),
        )) {
            val budget = CoreGuidedContinuation(initialMillis = 2_000L)

            val funded = budget.fund(1L, bigIntOf(1L), bigIntOf(1L), incumbent, 500L, remaining)

            assertTrue(funded)
            assertEquals(expectedLimit, budget.maximumMillis)
            assertEquals(1L, budget.grants)
        }
    }

    @Test
    fun `the same completed core should not renew its funding`() {
        val budget = CoreGuidedContinuation(initialMillis = 2_000L)
        budget.fund(1L, bigIntOf(1L), bigIntOf(1L), 2.0, 500L, 40_000L)

        val funded = budget.fund(1L, bigIntOf(1L), bigIntOf(1L), 2.0, 10_000L, 40_000L)

        assertFalse(funded)
        assertEquals(30_500L, budget.maximumMillis)
        assertEquals(1L, budget.grants)
    }

    @Test
    fun `fresh completed progress should extend an existing grant`() {
        val budget = CoreGuidedContinuation(initialMillis = 2_000L)
        budget.fund(1L, bigIntOf(1L), bigIntOf(1L), 10.0, 500L, 40_000L)

        val funded = budget.fund(2L, bigIntOf(2L), bigIntOf(1L), 10.0, 20_000L, 20_000L)

        assertTrue(funded)
        assertEquals(35_000L, budget.maximumMillis)
        assertEquals(2L, budget.grants)
    }

    @Test
    fun `productive cores should extend a work limited trial`() {
        val budget = CoreGuidedContinuation(initialWork = 20_000L)

        assertTrue(budget.fundWork(1L, bigIntOf(1L), bigIntOf(1L), 10.0, 5_000L))
        assertEquals(25_000L, budget.maximumWork)
        assertEquals(1L, budget.grants)
        assertFalse(budget.fundWork(1L, bigIntOf(1L), bigIntOf(1L), 10.0, 10_000L))
        assertTrue(budget.fundWork(2L, bigIntOf(2L), bigIntOf(1L), null, 20_000L))
        assertEquals(40_000L, budget.maximumWork)
        assertEquals(2L, budget.grants)
    }

    @Test
    fun `no new progress closed gap or missing caller time should keep the initial limit`() {
        val lower = bigIntOf(1L)
        for ((cores, rise, incumbent, remaining) in listOf(
            listOf(0L, bigIntOf(1L), 2.0, 40_000L),
            listOf(1L, BIG_ZERO, 2.0, 40_000L),
            listOf(1L, bigIntOf(1L), Double.NaN, 40_000L),
            listOf(1L, bigIntOf(1L), 2.0, null),
            listOf(1L, bigIntOf(1L), 2.0, 0L),
            listOf(1L, bigIntOf(1L), 1.0, 40_000L),
        )) {
            val budget = CoreGuidedContinuation(initialMillis = 2_000L)

            assertFalse(
                budget.fund(
                    cores as Long,
                    lower,
                    rise as BigInt,
                    incumbent as Double?,
                    0L,
                    remaining as Long?,
                ),
            )
            assertEquals(2_000L, budget.maximumMillis)
            assertEquals(0L, budget.grants)
        }
    }
}
