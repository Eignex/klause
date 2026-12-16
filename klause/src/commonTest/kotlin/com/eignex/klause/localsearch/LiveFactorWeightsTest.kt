package com.eignex.klause.localsearch

import kotlin.test.Test
import kotlin.test.assertContentEquals

class LiveFactorWeightsTest {
    @Test
    fun `snapshots should keep their values when either owner edits a shared page`() {
        val weights = LiveFactorWeights(3, FactorWeightSeed { 1.0 })
        weights[0] = 3.0
        val snapshot = weights.snapshot()

        weights[1] = 2.5
        snapshot[2] = 65535.0

        assertContentEquals(doubleArrayOf(3.0, 2.5, 1.0), weights.array)
        assertContentEquals(doubleArrayOf(3.0, 1.0, 65535.0), snapshot.array)
    }
}
