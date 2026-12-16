package com.eignex.klause.localsearch.movesource

import kotlin.test.Test
import kotlin.test.assertEquals

class GreedyBooleanOrderTest {
    @Test
    fun `drawn ranks should skip used coordinates across blocks`() {
        val expected = (0 until 2051).toMutableList()
        val order = GreedyBooleanOrder(expected.size)

        for (rank in intArrayOf(1023, 1023, 2048, 63, 63, 2045, 0, 0)) {
            assertEquals(expected.removeAt(rank), order.take(rank))
        }
    }
}
