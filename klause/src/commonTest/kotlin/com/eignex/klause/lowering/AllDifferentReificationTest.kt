package com.eignex.klause.lowering

import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNull

class AllDifferentReificationTest {
    @Test
    fun `a window should count every value between its bounds`() {
        assertEquals(6, allDifferentWindowSize(0L, 5L))
    }

    @Test
    fun `a window wider than an Int can address should be declined`() {
        assertNull(allDifferentWindowSize(0L, Long.MAX_VALUE))
    }
}
