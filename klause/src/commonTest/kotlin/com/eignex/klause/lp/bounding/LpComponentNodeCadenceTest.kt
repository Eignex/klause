package com.eignex.klause.lp.bounding

import kotlin.test.Test
import kotlin.test.assertFalse
import kotlin.test.assertTrue

class LpComponentNodeCadenceTest {
    @Test
    fun `a new cutoff reopens optional component queries`() {
        val cadence = LpComponentNodeCadence()
        val owner = Any()
        repeat(16) {
            assertTrue(cadence.shouldRun(owner, 10.0))
            cadence.record(owner, 10.0, false)
        }

        assertFalse(cadence.shouldRun(owner, 10.0))
        assertTrue(cadence.shouldRun(owner, 9.0))
    }

    @Test
    fun `an empty pruning window does not stop queries for the next owner`() {
        val cadence = LpComponentNodeCadence()
        val owner = Any()
        repeat(16) { cadence.record(owner, Double.POSITIVE_INFINITY, false) }

        assertFalse(cadence.shouldRun(owner, Double.POSITIVE_INFINITY))
        assertTrue(cadence.shouldRun(Any(), Double.POSITIVE_INFINITY))
    }
}
