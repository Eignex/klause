package com.eignex.klause.propagation

import com.eignex.klause.solver.search.ReclamationPreparation
import com.eignex.util.collections.storage.borrowBackingArray
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class IntEventOverflowTest {
    @Test
    fun `learned row subscriptions should keep their terms through cleanup and renumbering`() {
        val row = LearnedIntegerPropagator(atMostRow(intArrayOf(0), longArrayOf(1), 10))
        val index = IntEventOverflow()
        for (term in 0..3) index.subscribe(7, 10 + term, row, term)
        index.subscribe(7, 20, row, 4)

        index.sweep(1, ReclamationPreparation(4096L, 4096L, { false }, {})) { it == 11 }
        val renumbered = assertNotNull(index.remap(IntArray(11) { if (it == 1) -1 else it + 1 }, base = 10).first)

        val posting = assertNotNull(renumbered[7])
        val entries = (0 until posting.size).associate { i ->
            posting.factor(i) to if (posting.advisor(i) === row) posting.term(i) else null
        }
        assertEquals(mapOf(11 to 0, 13 to 2, 14 to 3, 21 to 4), entries)
    }

    @Test
    fun `small grants should release event entries beside a live posting`() {
        val index = IntEventOverflow()
        val row = IntEventAdvisor { _, _ -> false }
        index.subscribe(0, 0, row, 0)
        val bytes = index.primitiveCapacityBytes
        val references = index.referenceCapacity
        repeat(512) { index.subscribe((it + 1) * 4, it + 1, row, 0) }

        repeat(2048) {
            val budget = ReclamationPreparation(40L, 256L, { false }, {})
            try {
                index.sweep(1, budget) { it != 0 }
            } catch (_: ReclamationPreparation.Deferred) { }
            assertTrue(budget.work <= 40L)
        }

        assertEquals(1, index.size)
        assertEquals(bytes, index.primitiveCapacityBytes)
        assertEquals(references, index.referenceCapacity)
        assertEquals(listOf(0), assertNotNull(index[0]).factors.toIntArray().toList())
    }

    @Test
    fun `a later grant should retry an oversized surviving posting trim`() {
        val index = IntEventOverflow()
        val row = IntEventAdvisor { _, _ -> false }
        repeat(128) { index.subscribe(4, it, row, 0) }
        repeat(128) { index.subscribe(4, it + 128, row, 0) }

        repeat(256) {
            val budget = ReclamationPreparation(40L, 256L, { false }, {})
            try {
                index.sweep(1, budget) { it >= 128 }
            } catch (_: ReclamationPreparation.Deferred) { }
        }
        assertEquals(128, assertNotNull(index[4]).factors.size)
        assertEquals(256, assertNotNull(index[4]).factors.borrowBackingArray().size)
        repeat(8) {
            val budget = ReclamationPreparation(1536L, 3072L, { false }, {})
            try {
                index.sweep(1, budget) { it >= 128 }
            } catch (_: ReclamationPreparation.Deferred) { }
        }

        assertEquals(128, assertNotNull(index[4]).factors.borrowBackingArray().size)
        assertEquals((0 until 128).toSet(), assertNotNull(index[4]).factors.toSet())
    }

    @Test
    fun `new retirement behind the cursor should retain another cleanup opportunity`() {
        val index = IntEventOverflow()
        val row = IntEventAdvisor { _, _ -> false }
        index.subscribe(0, 0, row, 0)
        index.subscribe(0, 100, row, 0)
        for (factor in 1..64) index.subscribe(1000, factor, row, 0)
        repeat(8) {
            if (assertNotNull(index[0]).factors.size > 1) {
                val budget = ReclamationPreparation(40L, 256L, { false }, {})
                try {
                    index.sweep(1, budget) { it >= 100 }
                } catch (_: ReclamationPreparation.Deferred) { }
            }
        }
        assertEquals(1, assertNotNull(index[0]).factors.size)
        index.subscribe(0, 101, row, 0)
        var retry = true

        repeat(128) {
            if (retry) {
                val budget = ReclamationPreparation(40L, 256L, { false }, {})
                try {
                    index.sweep(2, budget) { it >= 100 }
                } catch (_: ReclamationPreparation.Deferred) { }
                retry = budget.progressed
            }
        }

        assertEquals(listOf(0), assertNotNull(index[0]).factors.toIntArray().toList())
        assertEquals((1..64).toSet(), assertNotNull(index[1000]).factors.toSet())
    }
}
