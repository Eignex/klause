package com.eignex.klause.theory.smt

import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertTrue

class DeferredBvProducerIndexTest {

    @Test
    fun `contiguous results across block boundaries and dense single-bit spills resolve exact entries and bits`() {
        val index = DeferredBvProducerIndex()
        val first = IntArray(64) { (19 + it) shl 1 }
        val second = IntArray(32) { (83 + it) shl 1 }
        val predA = intArrayOf(115 shl 1)
        val predB = intArrayOf(116 shl 1)
        val predC = intArrayOf(117 shl 1)
        val third = IntArray(64) { (118 + it) shl 1 }

        val entries = listOf(first, second, predA, predB, predC, third)
        val baseVars = IntArray(entries.size) { i ->
            val base = DeferredBvProducerIndex.contiguousBaseVar(entries[i])
            index.record(i, entries[i], base)
            base
        }

        assertEquals(-1, index.entryOf(-1))
        assertEquals(-1, index.entryOf(0))
        assertEquals(-1, index.entryOf(18))
        assertEquals(-1, index.entryOf(182))
        assertFalse(index.hasOverwrites)
        for (e in entries.indices) {
            val result = entries[e]
            for (bit in result.indices) {
                val v = result[bit] ushr 1
                assertEquals(e, index.entryOf(v))
                assertEquals(bit, index.bitOf(e, baseVars[e], v))
            }
        }
    }

    @Test
    fun `sparse gaps and out-of-order block prepends keep prior mappings and empty gaps intact`() {
        val index = DeferredBvProducerIndex()
        val high = IntArray(64) { (1_000_000 + it) shl 1 }
        val low = IntArray(32) { (100 + it) shl 1 }
        val mid = IntArray(16) { (500_010 + it) shl 1 }

        val highBase = DeferredBvProducerIndex.contiguousBaseVar(high)
        val lowBase = DeferredBvProducerIndex.contiguousBaseVar(low)
        val midBase = DeferredBvProducerIndex.contiguousBaseVar(mid)
        index.record(0, high, highBase)
        index.record(1, low, lowBase)
        index.record(2, mid, midBase)

        assertEquals(-1, index.entryOf(99))
        assertEquals(-1, index.entryOf(132))
        assertEquals(-1, index.entryOf(500_009))
        assertEquals(-1, index.entryOf(500_026))
        assertEquals(-1, index.entryOf(999_999))
        assertEquals(-1, index.entryOf(1_000_064))
        for (i in high.indices) {
            val v = high[i] ushr 1
            assertEquals(0, index.entryOf(v))
            assertEquals(i, index.bitOf(0, highBase, v))
        }
        for (i in low.indices) {
            val v = low[i] ushr 1
            assertEquals(1, index.entryOf(v))
            assertEquals(i, index.bitOf(1, lowBase, v))
        }
        for (i in mid.indices) {
            val v = mid[i] ushr 1
            assertEquals(2, index.entryOf(v))
            assertEquals(i, index.bitOf(2, midBase, v))
        }
    }

    @Test
    fun `non-contiguous and reversed result variables preserve exact supplied bit order`() {
        val index = DeferredBvProducerIndex()
        val reversed = intArrayOf(307 shl 1, 306 shl 1, 305 shl 1, 304 shl 1)
        val scattered = intArrayOf(4_000 shl 1, 12 shl 1, 10_005 shl 1, 300 shl 1, 4_003 shl 1)

        val reversedBase = DeferredBvProducerIndex.contiguousBaseVar(reversed)
        val scatteredBase = DeferredBvProducerIndex.contiguousBaseVar(scattered)
        assertEquals(-1, reversedBase)
        assertEquals(-1, scatteredBase)
        index.record(0, reversed, reversedBase)
        index.record(1, scattered, scatteredBase)

        for (i in reversed.indices) {
            val v = reversed[i] ushr 1
            assertEquals(0, index.entryOf(v))
            assertEquals(i, index.bitOf(0, reversedBase, v))
        }
        for (i in scattered.indices) {
            val v = scattered[i] ushr 1
            assertEquals(1, index.entryOf(v))
            assertEquals(i, index.bitOf(1, scatteredBase, v))
        }
        assertEquals(-1, index.entryOf(301))
        assertEquals(-1, index.entryOf(4_001))
        assertEquals(-1, index.entryOf(4_002))
    }

    @Test
    fun `overwriting a variable updates only that variable and preserves neighbors`() {
        val index = DeferredBvProducerIndex()
        val original = IntArray(8) { (64 + it) shl 1 }
        val replacement = intArrayOf(66 shl 1, 70 shl 1)

        val origBase = DeferredBvProducerIndex.contiguousBaseVar(original)
        val replBase = DeferredBvProducerIndex.contiguousBaseVar(replacement)
        index.record(0, original, origBase)
        assertFalse(index.hasOverwrites)
        index.record(1, replacement, replBase)
        assertTrue(index.hasOverwrites)

        assertEquals(0, index.entryOf(65))
        assertEquals(1, index.bitOf(0, origBase, 65))
        assertEquals(1, index.entryOf(66))
        assertEquals(0, index.bitOf(1, replBase, 66))
        assertEquals(0, index.entryOf(67))
        assertEquals(3, index.bitOf(0, origBase, 67))
        assertEquals(1, index.entryOf(70))
        assertEquals(1, index.bitOf(1, replBase, 70))
        assertEquals(0, index.entryOf(71))
        assertEquals(7, index.bitOf(0, origBase, 71))
    }
}
