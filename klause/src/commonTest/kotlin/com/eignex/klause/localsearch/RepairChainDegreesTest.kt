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

        val target = book.worstRegressed(intArrayOf(5, 1)::get, doubleArrayOf(1.0, 2.0)::get)

        assertEquals(0, target)
    }

    @Test
    fun `a narrow walk after growth should retain its tied target and forget old factors`() {
        val book = RepairChainDegrees()
        val degrees = IntArray(80) { 1 }
        val weights = DoubleArray(80) { 1.0 }
        book.record(1, 0)
        book.record(2, 0)
        val target = book.worstRegressed(degrees::get, weights::get)
        book.clear()
        for (fid in degrees.indices) book.record(fid, 0)
        book.clear()
        book.record(1, 0)
        book.record(2, 0)
        degrees[0] = 100

        assertEquals(target, book.worstRegressed(degrees::get, weights::get))
        book.clear()
        assertEquals(-1, book.worstRegressed(degrees::get, weights::get))
    }
}
