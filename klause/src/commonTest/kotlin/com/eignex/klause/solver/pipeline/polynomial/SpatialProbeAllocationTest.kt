package com.eignex.klause.solver.pipeline.polynomial

import kotlin.test.Test
import kotlin.test.assertFalse
import kotlin.test.assertTrue

class SpatialProbeAllocationTest {
    @Test
    fun `a waiting helper cannot displace a probe until a peer improves`() {
        val allocation = SpatialProbeAllocation()
        allocation.helperOpened()
        assertFalse(allocation.retireBeforeRestart(1))
        allocation.improved(2)
        assertTrue(allocation.retireBeforeRestart(1))
    }

    @Test
    fun `each helper takes at most one lane and the latest improving probe survives`() {
        val allocation = SpatialProbeAllocation()
        allocation.improved(1)
        assertFalse(allocation.retireBeforeRestart(2))
        allocation.helperOpened()
        assertTrue(allocation.retireBeforeRestart(2))
        assertFalse(allocation.retireBeforeRestart(3))
        allocation.improved(3)
        allocation.helperOpened()
        assertFalse(allocation.retireBeforeRestart(3))
        assertTrue(allocation.retireBeforeRestart(1))
    }
}
