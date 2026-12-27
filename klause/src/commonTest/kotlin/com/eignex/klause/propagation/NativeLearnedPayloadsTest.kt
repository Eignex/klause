package com.eignex.klause.propagation

import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertTrue

class NativeLearnedPayloadsTest {
    @Test
    fun `cached nonadjacent payload pages should remain readable without a cold lookup`() {
        val payloads = NativeLearnedPayloads()
        repeat(192) { payloads.add(intArrayOf(it, -it)) }
        payloads[64]
        payloads[128]
        val budget = ReclamationPreparation(0L, 256L, { false }, {})

        val values = payloads.usingBudget(budget) {
            listOf(payloads[64].toList(), payloads[128].toList())
        }

        assertEquals(listOf(listOf(64, -64), listOf(128, -128)), values)
        assertEquals(0L, budget.work)
    }

    @Test
    fun `cached absent payload pages should remain absent without another lookup`() {
        val payloads = NativeLearnedPayloads()
        repeat(128) { payloads.add(intArrayOf(it)) }
        assertEquals(0, payloads.length(128))
        assertEquals(0, payloads.length(192))
        val budget = ReclamationPreparation(0L, 256L, { false }, {})

        val lengths = payloads.usingBudget(budget) {
            listOf(payloads.length(128), payloads.length(192))
        }

        assertEquals(listOf(0, 0), lengths)
        assertEquals(0L, budget.work)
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
    fun `a revived queued page should survive later directory cleanup`() {
        val payloads = NativeLearnedPayloads()
        repeat(192) { payloads.add(intArrayOf(0, 2)) }
        val source = payloads[128]
        for (index in 64..127) payloads.release(index)
        payloads.move(128, 64)

        payloads.sweepDirectory(ReclamationPreparation(24L, 256L, { false }, {}))

        assertContentEquals(source, payloads[64])
        assertEquals(0, payloads.length(128))
    }

    @Test
    fun `releasing absent slots should preserve an empty queued page until funded unlink`() {
        val payloads = NativeLearnedPayloads()
        repeat(64) { payloads.add(intArrayOf(0, 2)) }
        for (index in 1..63) payloads.release(index)
        payloads.release(0)

        payloads.release(63)

        assertFalse(sweepFinished(payloads::sweepDirectory))
        payloads.sweepDirectory(ReclamationPreparation(1_000L, 256L, { false }, {}))
        assertTrue(sweepFinished(payloads::sweepDirectory))
        assertEquals(0, payloads.length(0))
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

    @Test
    fun `prepare remap should defer when work or scratch cannot cover long moved clauses`() {
        val payloads = NativeLearnedPayloads()
        repeat(64) { payloads.add(intArrayOf(0, 2)) }
        val longClause = IntArray(4096) { it }
        repeat(4) { payloads.add(longClause) }
        val retained = BooleanArray(68) { it >= 64 }

        val tightScratch = ReclamationPreparation(10_000_000L, 64_000L, { false }, {})
        assertFailsWith<ReclamationPreparation.Deferred> { payloads.prepareRetainedRemap(tightScratch, retained) }

        val tightWork = ReclamationPreparation(100_000L, 10_000_000L, { false }, {})
        assertFailsWith<ReclamationPreparation.Deferred> { payloads.prepareRetainedRemap(tightWork, retained) }

        val funded = ReclamationPreparation(10_000_000L, 10_000_000L, { false }, {})
        payloads.prepareRetainedRemap(funded, retained)
        funded.ready()
    }
}
