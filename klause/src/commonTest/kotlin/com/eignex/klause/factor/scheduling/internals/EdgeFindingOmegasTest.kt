package com.eignex.klause.factor.scheduling.internals

import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertNull
import kotlin.test.assertTrue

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

    @Test
    fun `alternating demands should reuse cached suffix bounds and windows`() {
        val k = 64
        val ests = LongArray(k) { 0L }
        val lcts = LongArray(k) { 32L }
        val energies = LongArray(k) { 1L }
        val sorting = SchedulingSortScratch(k)
        val order = sorting.byTime(lcts)
        val ranks = sorting.descendingStartRanks(order, ests)

        var groupedSteps = 0
        val grouped = EdgeFindingOmegas(order, ranks, ests, lcts, energies)
        repeat(k) { assertEquals(32L, grouped.earliestStartAfter(k, 1L, 2L) { groupedSteps++ }) }
        repeat(k) { assertEquals(32L, grouped.earliestStartAfter(k, 2L, 2L) { groupedSteps++ }) }

        var alternatingSteps = 0
        val alternating = EdgeFindingOmegas(order, ranks, ests, lcts, energies)
        for (i in 0 until 2 * k) {
            val demand = if (i % 2 == 0) 1L else 2L
            assertEquals(32L, alternating.earliestStartAfter(k, demand, 2L) { alternatingSteps++ })
            assertEquals(0L, alternating.windowStart)
            assertEquals(32L, alternating.windowEnd)
        }

        assertEquals(groupedSteps, alternatingSteps)
        assertTrue(alternatingSteps <= 3 * k, "expected one build and two scans, got $alternatingSteps")
    }

    @Test
    fun `alternating absent bounds should also be cached per window`() {
        val k = 32
        val ests = LongArray(k) { 0L }
        val lcts = LongArray(k) { 100L }
        val energies = LongArray(k) { 1L }
        val sorting = SchedulingSortScratch(k)
        val order = sorting.byTime(lcts)
        val ranks = sorting.descendingStartRanks(order, ests)
        val omegas = EdgeFindingOmegas(order, ranks, ests, lcts, energies)

        var steps = 0
        for (i in 0 until 2 * k) {
            val demand = if (i % 2 == 0) 1L else 2L
            assertNull(omegas.earliestStartAfter(k, demand, 10L) { steps++ })
        }

        assertTrue(steps <= 3 * k, "expected cached null results, got $steps")
    }

    @Test
    fun `interrupted suffix scan and reused scratch should stay consistent`() {
        val ests = longArrayOf(0, 0, 0, 0)
        val lcts = longArrayOf(2, 2, 2, 2)
        val energies = longArrayOf(1, 1, 1, 1)
        val sorting = SchedulingSortScratch(4)
        val order = sorting.byTime(lcts)
        val ranks = sorting.descendingStartRanks(order, ests)
        val scratch = OmegaScratch(4)
        val omegas = EdgeFindingOmegas(order, ranks, ests, lcts, energies, scratch)

        var calls = 0
        assertFailsWith<IllegalStateException> {
            omegas.earliestStartAfter(4, 1L, 2L) {
                if (++calls == 2) error("interrupt during build")
            }
        }
        calls = 0
        assertFailsWith<IllegalStateException> {
            omegas.earliestStartAfter(4, 1L, 2L) {
                if (++calls == 6) error("interrupt during scan")
            }
        }
        assertEquals(2L, omegas.earliestStartAfter(4, 1L, 2L))
        assertEquals(0L, omegas.windowStart)
        assertEquals(2L, omegas.windowEnd)

        val nextEnergies = longArrayOf(2, 2, 2, 2)
        val fresh = EdgeFindingOmegas(order, ranks, ests, lcts, nextEnergies, scratch)
        assertEquals(4L, fresh.earliestStartAfter(4, 2L, 2L))
    }
}
