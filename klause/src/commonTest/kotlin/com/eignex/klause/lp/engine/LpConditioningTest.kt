package com.eignex.klause.lp.engine

import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse

class LpConditioningTest {

    @Test
    fun `coefficients spanning decades should fall outside the no-scaling window`() {
        val spread = lpConditioning(singleRowLp(longArrayOf(1L, 1_000_000L), Relation.LE, 10L) {
            addVar(0L, 5L, cost = 1L)
            addVar(0L, 5L, cost = 1L)
        })

        assertEquals(1.0, spread.minValue)
        assertEquals(1_000_000.0, spread.maxValue)
        assertEquals(1_000_000.0, spread.matrixRatio)
        assertFalse(spread.withinHighsNoScalingWindow)
    }

    @Test
    fun `conditioning should exclude slack columns from the matrix ratio`() {
        val spread = lpConditioning(singleRowLp(longArrayOf(1_000_000L), Relation.LE, 10L) {
            addVar(0L, 5L, cost = 1L)
        })

        assertEquals(1, spread.entries)
        assertEquals(1.0, spread.matrixRatio)
        assertEquals(1_000_000.0, spread.maxValue)
        assertFalse(spread.withinHighsNoScalingWindow)
    }
}
