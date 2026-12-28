package com.eignex.klause.lp.engine

import com.eignex.util.concurrent.executionScope
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse

class PrimalPricingTest {
    @Test
    fun `parallel pricing breaks weighted ties in column order and reads the current basis`() {
        val size = 3 * PRICING_COLUMNS_PER_LANE + 1
        val status = Array(size) { VarStatus.AT_LOWER }
        val costs = DoubleArray(size)
        val fixed = BooleanArray(size)
        val weights = DoubleArray(size) { 1.0 }
        costs[0] = -9.0
        fixed[0] = true
        costs[1] = -1.0
        val middle = size / 2
        status[middle] = VarStatus.FREE
        costs[middle] = 4.0
        weights[middle] = 4.0
        costs[size - 1] = -2.0

        executionScope(3) { scope ->
            val pricing = PrimalPricing(status, fixed, costs, weights, 0.0, scope)
            val selected = pricing.select(bland = false)
            assertEquals(middle, selected.column)
            assertFalse(selected.atLower)
            status[middle] = VarStatus.BASIC
            assertEquals(size - 1, pricing.select(bland = false).column)
            assertEquals(1, pricing.select(bland = true).column)
        }
    }
}
