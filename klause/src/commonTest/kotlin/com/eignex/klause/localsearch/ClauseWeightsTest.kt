package com.eignex.klause.localsearch

import kotlin.test.Test
import kotlin.test.assertEquals

class ClauseWeightsTest {
    @Test
    fun `weight updates should leave prior snapshots unchanged`() {
        val live = ClauseWeights(2)
        repeat(255) { live.bump(0, implied = false, increment = 1.0) }
        val snapshot = live.copy()

        live.bump(0, implied = false, increment = 1.0)
        live.bump(1, implied = true, increment = 1.0)
        snapshot.bump(0, implied = false, increment = 2.0)

        assertEquals(257.0, live.weight(0, implied = false))
        assertEquals(258.0, snapshot.weight(0, implied = false))
        assertEquals(IMPLIED_FACTOR_INITIAL_WEIGHT, snapshot.weight(1, implied = true))
    }
}
