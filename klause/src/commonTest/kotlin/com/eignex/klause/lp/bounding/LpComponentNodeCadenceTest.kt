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
}
