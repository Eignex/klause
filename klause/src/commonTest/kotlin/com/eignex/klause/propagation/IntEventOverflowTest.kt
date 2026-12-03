package com.eignex.klause.propagation

import com.eignex.util.collections.storage.borrowBackingArray
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class IntEventOverflowTest {
    @Test
    fun `paired bound subscriptions should retain separate ordered postings`() {
        val index = IntEventOverflow()
        val lower = IntEvent.pack(3, IntEvent.LB_RAISED)
        val upper = IntEvent.pack(3, IntEvent.UB_LOWERED)
        index.subscribe(lower, 10)

        index.subscribeBounds(3, 11)
        index.subscribe(upper, 12)
        index.subscribeBounds(3, 13)

        assertEquals(listOf(10, 11, 13), assertNotNull(index[lower]).toIntArray().toList())
        assertEquals(listOf(11, 12, 13), assertNotNull(index[upper]).toIntArray().toList())
    }

    @Test
    fun `paired bound subscriptions should reuse the populated search path`() {
        val paired = IntEventOverflow()
        val separate = IntEventOverflow()
        for (key in 0..15) {
            paired.subscribe(key, 0)
            separate.subscribe(key, 0)
        }

        assertTrue(paired.subscribeBounds(3, 1) < separate.subscribe(12, 1) + separate.subscribe(13, 1))
    }

    @Test
    fun `small grants should release event entries beside a live posting`() {
        val index = IntEventOverflow()
        index.subscribe(0, 0)
        val bytes = index.primitiveCapacityBytes
        val references = index.referenceCapacity
        repeat(512) { index.subscribe((it + 1) * 4, it + 1) }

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
        assertEquals(listOf(0), assertNotNull(index[0]).toIntArray().toList())
    }

    @Test
    fun `a later grant should retry an oversized surviving posting trim`() {
        val index = IntEventOverflow()
        repeat(128) { index.subscribe(4, it) }
        repeat(128) { index.subscribe(4, it + 128) }

        repeat(256) {
            val budget = ReclamationPreparation(40L, 256L, { false }, {})
            try {
                index.sweep(1, budget) { it >= 128 }
            } catch (_: ReclamationPreparation.Deferred) { }
        }
        assertEquals(128, assertNotNull(index[4]).size)
        assertEquals(256, assertNotNull(index[4]).borrowBackingArray().size)
        repeat(8) {
            val budget = ReclamationPreparation(512L, 1024L, { false }, {})
            try {
                index.sweep(1, budget) { it >= 128 }
            } catch (_: ReclamationPreparation.Deferred) { }
        }

        assertEquals(128, assertNotNull(index[4]).borrowBackingArray().size)
        assertEquals((0 until 128).toSet(), assertNotNull(index[4]).toSet())
    }

    @Test
    fun `new retirement behind the cursor should retain another cleanup opportunity`() {
        val index = IntEventOverflow()
        index.subscribe(0, 0)
        index.subscribe(0, 100)
        for (factor in 1..64) index.subscribe(1000, factor)
        repeat(8) {
            if (assertNotNull(index[0]).size > 1) {
                val budget = ReclamationPreparation(40L, 256L, { false }, {})
                try {
                    index.sweep(1, budget) { it >= 100 }
                } catch (_: ReclamationPreparation.Deferred) { }
            }
        }
        assertEquals(1, assertNotNull(index[0]).size)
        index.subscribe(0, 101)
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

        assertEquals(listOf(0), assertNotNull(index[0]).toIntArray().toList())
        assertEquals((1..64).toSet(), assertNotNull(index[1000]).toSet())
    }
}
