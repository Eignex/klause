package com.eignex.klause.lp.engine

import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertNull

class LpComponentStagingTest {
    @Test
    fun `an exhausted construction reservation should not offer an unbounded grant`() {
        val staging = LpComponentStaging(6L, ExecutionControl.Never)
        staging.reserveConstruction(6L)

        val allowance = staging.beginConstruction()

        assertNull(allowance)
        assertEquals(6L, staging.reservedConstructionWork)
    }

    @Test
    fun `later reservations should spend previously reported numerical work`() {
        val staging = LpComponentStaging(20L, ExecutionControl.Never)
        staging.reserveConstruction(6L)
        staging.beginConstruction()
        staging.recordConstruction(LpSolveMetrics(workOps = 10L))

        assertFailsWith<LpProjectionStop> { staging.reserveConstruction(5L) }

        assertEquals(16L, staging.work)
    }
}
