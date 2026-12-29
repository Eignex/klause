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
        assertFalse(allocation.retireBeforeRestart(1))
        assertTrue(allocation.retireBeforeRestart(1))
    }

    @Test
    fun `each helper takes at most one lane even if several probes have stalled twice`() {
        val allocation = SpatialProbeAllocation()
        allocation.improved(1)
        assertFalse(allocation.retireBeforeRestart(2))
        allocation.helperOpened()
        assertFalse(allocation.retireBeforeRestart(2))
        assertFalse(allocation.retireBeforeRestart(3))
        assertTrue(allocation.retireBeforeRestart(2))
        assertFalse(allocation.retireBeforeRestart(3))
        allocation.helperOpened()
        assertTrue(allocation.retireBeforeRestart(3))
    }

    @Test
    fun `a probe that improves on its retry protects its lane alongside the previous contributor`() {
        val allocation = SpatialProbeAllocation()
        allocation.helperOpened()
        allocation.improved(1)
        assertFalse(allocation.retireBeforeRestart(2))
        allocation.improved(2)
        repeat(2) {
            assertFalse(allocation.retireBeforeRestart(1))
            assertFalse(allocation.retireBeforeRestart(2))
        }
    }
}
