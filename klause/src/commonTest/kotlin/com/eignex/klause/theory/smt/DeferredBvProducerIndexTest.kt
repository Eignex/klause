package com.eignex.klause.theory.smt

import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertTrue

class DeferredBvProducerIndexTest {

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

        for (v in intArrayOf(99, 132, 500_009, 500_026, 999_999, 1_000_064)) {
            assertEquals(-1, index.entryOf(v))
        }
        val entries = listOf(Triple(0, high, highBase), Triple(1, low, lowBase), Triple(2, mid, midBase))
        for ((entry, bits, base) in entries) {
            for (i in bits.indices) {
                val v = bits[i] ushr 1
                assertEquals(entry, index.entryOf(v))
                assertEquals(i, index.bitOf(entry, base, v))
            }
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

        for ((entry, bits, base) in listOf(Triple(0, reversed, reversedBase), Triple(1, scattered, scatteredBase))) {
            for (i in bits.indices) {
                val v = bits[i] ushr 1
                assertEquals(entry, index.entryOf(v))
                assertEquals(i, index.bitOf(entry, base, v))
            }
        }
        for (v in intArrayOf(301, 4_001, 4_002)) assertEquals(-1, index.entryOf(v))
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

        for ((v, entry, bit) in listOf(
            Triple(65, 0, 1), Triple(66, 1, 0), Triple(67, 0, 3), Triple(70, 1, 1), Triple(71, 0, 7),
        )) {
            assertEquals(entry, index.entryOf(v))
            assertEquals(bit, index.bitOf(entry, if (entry == 0) origBase else replBase, v))
        }
    }
}
