package com.eignex.klause.propagation

import com.eignex.klause.solver.search.ReclamationPreparation
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertTrue

class NativeLearnedPayloadsTest {
    @Test
    fun `a slab whose next doubling exceeds the array range should grow to the requested length`() {
        val current = 1_500_000_000

        assertEquals(current + 1, NativeLearnedPayloads.slabCapacityFor(current, current + 1))
    }

    @Test
    fun `admission should reject a combined live span outside the array range`() {
        val payloads = NativeLearnedPayloads()
        payloads.add(intArrayOf(2))

        assertFailsWith<IllegalArgumentException> { payloads.admissionWork(Int.MAX_VALUE) }
    }

    @Test
    fun `admission should price repacking when only the unreclaimed span exceeds the array range`() {
        val payloads = NativeLearnedPayloads()
        payloads.add(intArrayOf(2))
        payloads.add(intArrayOf(4))
        payloads.release(0)

        val price = payloads.pageFor(1).growthWork(2, Int.MAX_VALUE - 1)

        assertTrue(price > 0L)
    }

    @Test
    fun `remapping should defer when survivors from two pages cannot share a slab`() {
        val payloads = NativeLearnedPayloads()
        repeat(65) { payloads.add(intArrayOf(it)) }
        payloads.pageFor(64).lengths[0] = Int.MAX_VALUE
        val retained = BooleanArray(65) { it == 0 || it == 64 }
        val budget = ReclamationPreparation(Long.MAX_VALUE, Long.MAX_VALUE, { false }, {})

        assertFailsWith<ReclamationPreparation.Deferred> { payloads.prepareRetainedRemap(budget, retained) }
    }

    @Test
    fun `failed cold lookups should preserve the colliding cached payload page`() {
        val payloads = NativeLearnedPayloads()
        repeat(64 * 2049 + 1) { payloads.add(intArrayOf(it)) }
        payloads[64]
        val colliding = payloads[64 * 2049]
        val unfunded = ReclamationPreparation(0L, 256L, { false }, {})
        val cancelled = ReclamationPreparation(10_000L, 256L, { true }, {})

        for (budget in listOf(unfunded, cancelled)) {
            payloads.usingBudget(budget) {
                assertFailsWith<ReclamationPreparation.Deferred> { payloads[64] }
            }
        }

        payloads.usingBudget(unfunded) {
            assertContentEquals(colliding, payloads[64 * 2049])
            assertFailsWith<ReclamationPreparation.Deferred> { payloads[64] }
        }
        assertEquals(0L, unfunded.work)
        assertEquals(0L, cancelled.work)
        assertEquals(64, payloads[64][0])
    }

    @Test
    fun `unlink and revival should replace cached payload presence and absence`() {
        val payloads = NativeLearnedPayloads()
        repeat(192) { payloads.add(intArrayOf(it)) }
        payloads[64]
        val survivor = payloads[128]
        for (index in 64..127) payloads.release(index)
        val unfunded = ReclamationPreparation(0L, 256L, { false }, {})

        payloads.sweepDirectory(ReclamationPreparation(24L, 256L, { false }, {}))

        payloads.usingBudget(unfunded) {
            assertFailsWith<ReclamationPreparation.Deferred> { payloads.length(64) }
        }
        assertEquals(0, payloads.length(64))
        payloads.move(128, 64)
        payloads.usingBudget(unfunded) { assertContentEquals(survivor, payloads[64]) }
        assertEquals(0, payloads.length(128))
    }

    @Test
    fun `small cleanup slices should finish beside surviving payloads`() {
        val payloads = NativeLearnedPayloads()
        repeat(64) { payloads.add(intArrayOf(0, 2)) }
        val first = payloads[0]
        repeat(20_000) { payloads.add(intArrayOf(4, 6)) }
        for (index in 64 until payloads.size) payloads.release(index)

        repeat(512) {
            val budget = ReclamationPreparation(40L, 256L, { false }, {})
            try {
                payloads.sweepDirectory(budget)
            } catch (_: ReclamationPreparation.Deferred) { }
            assertTrue(budget.work <= 40L)
        }

        assertTrue(sweepFinished(payloads::sweepDirectory))
        assertContentEquals(first, payloads[0])
        assertEquals(0, payloads.length(64))
    }

    @Test
    fun `cancellation after directory funding should preserve the pending owner`() {
        val payloads = NativeLearnedPayloads()
        repeat(128) { payloads.add(intArrayOf(0, 2)) }
        for (index in 64..127) payloads.release(index)
        var work = 0L
        val cancelled = ReclamationPreparation(24L, 256L, { work >= 24L }, { work += it })

        assertFailsWith<ReclamationPreparation.Deferred> { payloads.sweepDirectory(cancelled) }

        assertEquals(24L, work)
        assertFalse(sweepFinished(payloads::sweepDirectory))
        payloads.sweepDirectory(ReclamationPreparation(1_000L, 256L, { false }, {}))
        assertTrue(sweepFinished(payloads::sweepDirectory))
        assertEquals(2, payloads.length(0))
    }

    @Test
    fun `absent-slot release should preserve a revived queued payload page`() {
        val payloads = NativeLearnedPayloads()
        repeat(192) { payloads.add(intArrayOf(0, 2)) }
        val survivor = payloads[128]
        for (index in 64..127) payloads.release(index)
        payloads.move(128, 64)

        payloads.release(127)
        payloads.sweepDirectory(ReclamationPreparation(24L, 256L, { false }, {}))

        assertContentEquals(survivor, payloads[64])
        assertEquals(0, payloads.length(127))
        assertEquals(0, payloads.length(128))
    }
}
