package com.eignex.klause.factor.scheduling.internals

import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals

class EdgeFindingOmegasTest {
    @Test
    fun `growing windows should preserve the earlier completion among equal starts`() {
        val ests = longArrayOf(2, 2, 6, 0, 10)
        val lcts = longArrayOf(4, 12, 14, 7, 18)
        val energies = longArrayOf(6, 1, 20, 4, 8)
        val sorting = SchedulingSortScratch(8)
        val order = sorting.byTime(lcts)
        val ranks = sorting.descendingStartRanks(order, ests)
        val omegas = EdgeFindingOmegas(order, ranks, ests, lcts, energies)

        assertEquals(3L, omegas.earliestStartAfter(2, 2, 4))
        assertEquals(2L, omegas.windowStart)
        assertEquals(4L, omegas.windowEnd)
        assertEquals(3L, omegas.earliestStartAfter(3, 2, 4))
        assertEquals(2L, omegas.windowStart)
        assertEquals(4L, omegas.windowEnd)
        assertEquals(4L, omegas.earliestStartAfter(3, 4, 4))
        assertEquals(2L, omegas.windowStart)
        assertEquals(4L, omegas.windowEnd)
        assertEquals(8L, omegas.earliestStartAfter(4, 2, 4))
        assertEquals(6L, omegas.windowStart)
        assertEquals(14L, omegas.windowEnd)
    }

    @Test
    fun `sorting start ranks should leave the live completion order intact`() {
        val sorting = SchedulingSortScratch(40)
        val lcts = LongArray(19) { (it * 7L) % 19 }
        val ests = LongArray(19) { it % 4L }
        val order = sorting.prepareSweep(CumulativeThetaTree(19, 3), ests, lcts)

        val ranks = sorting.descendingStartRanks(order, ests)

        val expected = lcts.indices.sortedBy { lcts[it] }
        assertContentEquals(expected.toIntArray(), order.copyOf(19))
        assertContentEquals(expected.indices.sortedByDescending { ests[expected[it]] }.toIntArray(), ranks.copyOf(19))
    }
}
