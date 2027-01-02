package com.eignex.klause.bnb.linear

import com.eignex.klause.bnb.BnbTuning
import kotlin.test.Test
import kotlin.test.assertFalse
import kotlin.test.assertTrue

class NumericalLinearSchedulesTest {
    @Test
    fun `node cut schedule gates depth and cadence`() {
        val tuning = BnbTuning.DEFAULT.copy(
            nodeCutMaxDepth = 4,
            nodeCutFullDepth = 2,
            nodeCutCadence = 3L,
            nodeCutMaxCuts = 4,
        )
        val schedule = BnbNodeCutSchedule(tuning)

        assertFalse(schedule.shouldSeparate(0))
        assertTrue(schedule.shouldSeparate(1))
        assertTrue(schedule.shouldSeparate(2))
        assertFalse(schedule.shouldSeparate(5))
        assertFalse(schedule.shouldSeparate(3))
        assertTrue(schedule.shouldSeparate(3))
        assertFalse(schedule.shouldSeparate(3))
        assertFalse(schedule.shouldSeparate(3))
        assertTrue(schedule.shouldSeparate(3))
    }

    @Test
    fun `rounding cadence starts after the always active depths`() {
        val schedule = BnbDepthCadence(fullDepth = 2, cadence = 3L)

        assertTrue(schedule.shouldRun(1))
        assertTrue(schedule.shouldRun(2))
        assertTrue(schedule.shouldRun(3))
        assertFalse(schedule.shouldRun(4))
        assertFalse(schedule.shouldRun(3))
        assertTrue(schedule.shouldRun(5))
    }
}
