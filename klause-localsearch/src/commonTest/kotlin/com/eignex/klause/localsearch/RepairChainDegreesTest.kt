package com.eignex.klause.localsearch

import kotlin.test.Test
import kotlin.test.assertEquals

class RepairChainDegreesTest {
    @Test
    fun `regression should be measured against the first recorded degree`() {
        val book = RepairChainDegrees()
        book.record(0, 2)
        book.record(0, 5)
        book.record(1, 0)

        val target = book.worstRegressed(intArrayOf(5, 1), doubleArrayOf(1.0, 2.0))

        assertEquals(0, target)
    }

    @Test
    fun `a new walk should ignore regressions from the previous walk`() {
        val book = RepairChainDegrees()
        book.record(0, 0)
        book.clear()
        book.record(1, 0)

        assertEquals(1, book.worstRegressed(intArrayOf(100, 1), doubleArrayOf(1.0, 1.0)))
    }
}
