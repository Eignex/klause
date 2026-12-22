package com.eignex.klause.backtrack

import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith

class BacktrackParamsTest {
    @Test
    fun `LP admission captures the remaining worker node horizon`() {
        val quota = NodeBudget(12_000L).quotas(3)[1]
        quota.spend()
        quota.spend()

        val params = BacktrackParams(randomSeed = 0L, nodeBudget = quota).lpParams()
        quota.spend()

        assertEquals(79_960_000L, params.componentReuseWorkHorizon)
        assertEquals(params.componentReuseWorkHorizon, params.copy().componentReuseWorkHorizon)
    }

    @Test
    fun `LP admission horizon saturates for large node allowances`() {
        val params = BacktrackParams(randomSeed = 0L, nodeBudget = NodeBudget(1_000_000_000_000_000L))

        val horizon = params.lpParams().componentReuseWorkHorizon

        assertEquals(Long.MAX_VALUE, horizon)
    }

    @Test
    fun `non-positive luby units should be rejected during construction`() {
        for (base in listOf(0L, -1L, Long.MIN_VALUE)) {
            assertFailsWith<IllegalArgumentException> { BacktrackParams(randomSeed = 0L, lubyRestartBase = base) }
        }
    }

    @Test
    fun `negative inprocessing warmup should be rejected during construction`() {
        for (work in listOf(-1L, Long.MIN_VALUE)) {
            assertFailsWith<IllegalArgumentException> { BacktrackParams(
                randomSeed = 0L,
                inprocessingWarmupWork = work,
            ) }
        }
    }
}
