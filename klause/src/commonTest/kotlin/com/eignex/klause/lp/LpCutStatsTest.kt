package com.eignex.klause.lp

import com.eignex.klause.stats.NO_MAX
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNull

class LpCutStatsTest {
    @Test
    fun `a declined cut build should not report active rows`() {
        val sink = LpStatsSink()

        val built: Any? = sink.observeCutBuild(2) { null }

        assertNull(built)
        assertEquals(2.0, sink.snapshot().cutSelected.sum)
        assertEquals(NO_MAX, sink.snapshot().cutActive)
    }
}
