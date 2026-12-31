package com.eignex.klause.lp.backtrack

import kotlin.test.Test
import kotlin.test.assertFalse

class RootLpDutyCycleTest {
    @Test
    fun `saturated root work should not permit repeated attempts`() {
        val cycle = RootLpDutyCycle()
        cycle.record(Long.MAX_VALUE, Long.MAX_VALUE)
        assertFalse(cycle.allows(Long.MAX_VALUE))
    }
}
