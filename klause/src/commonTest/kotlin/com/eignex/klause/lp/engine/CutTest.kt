package com.eignex.klause.lp.engine

import kotlin.test.Test
import kotlin.test.assertEquals

class CutTest {
    @Test
    fun `cuts sharing terms should retain their row after reader mutation`() {
        val cut = Cut(intArrayOf(0), longArrayOf(1L), Relation.LE, 2L)
        val reclassified = cut.withFamily(CutFamily.GOMORY)
        cut.cols[0] = 3
        reclassified.coeffs[0] = 5L

        assertEquals(Cut(intArrayOf(0), longArrayOf(1L), Relation.LE, 2L).key(), reclassified.key())
    }
}
