package com.eignex.klause.lp.backtrack

import kotlin.test.Test
import kotlin.test.assertFalse
import kotlin.test.assertTrue

class RootLpDutyCycleTest {
    @Test
    fun `a partial root run should charge the work it spent`() {
        val cycle = RootLpDutyCycle()
        cycle.record(100L, 103L)
        assertFalse(cycle.allows(105L))
        assertTrue(cycle.allows(106L))
    }

    @Test
    fun `saturated root work should not permit repeated attempts`() {
        val cycle = RootLpDutyCycle()
        cycle.record(Long.MAX_VALUE, Long.MAX_VALUE)
        assertFalse(cycle.allows(Long.MAX_VALUE))
    }
}
