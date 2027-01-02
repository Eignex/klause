package com.eignex.klause.lp.engine

import kotlin.test.Test
import kotlin.test.assertContentEquals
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

    @Test
    fun `cuts should canonicalize unsorted repeated and zero terms at construction`() {
        val cut = Cut(intArrayOf(3, 1, 3, 2), longArrayOf(4L, 0L, -1L, -2L), Relation.LE, 5L)
        val canonical = Cut(intArrayOf(2, 3), longArrayOf(-2L, 3L), Relation.LE, 5L)

        assertContentEquals(intArrayOf(2, 3), cut.cols)
        assertContentEquals(longArrayOf(-2L, 3L), cut.coeffs)
        assertEquals(canonical.key(), cut.key())
        assertEquals(canonical.intervalKey, cut.intervalKey)
    }
}
