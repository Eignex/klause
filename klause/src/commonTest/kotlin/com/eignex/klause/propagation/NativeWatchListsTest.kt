package com.eignex.klause.propagation

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.util.SharingMemoryObservation
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class NativeWatchListsTest {
    @Test
    fun `initial postings should follow source order through units and descending pairs`() {
        val watches = NativeWatchLists(arrayOf(
            Clause(intArrayOf(4, 0)),
            Clause(intArrayOf(0)),
            Clause(intArrayOf(2, 0, 4)),
        ), 6)

        val entries = LongArray(watches.size(0)) { watches[0, it] }

        assertContentEquals(longArrayOf(packNativeWatch(0, 4), packNativeWatch(2, 2)), entries)
    }

    @Test
    fun `sessions sharing source postings should own their watch updates`() {
        val seed = NativeWatchSeed(arrayOf(
            Clause(intArrayOf(0, 2, 4)),
            Clause(intArrayOf(0, 6)),
        ), 8)
        val first = NativeWatchLists(seed)
        val second = NativeWatchLists(seed)

        first[0, 0] = first[0, 1]
        first.removeLast(0)
        first.append(4, packNativeWatch(0, 2))

        assertContentEquals(longArrayOf(packNativeWatch(1, 6)), LongArray(first.size(0)) { first[0, it] })
        assertContentEquals(
            longArrayOf(packNativeWatch(0, 2), packNativeWatch(1, 6)),
            LongArray(second.size(0)) { second[0, it] },
        )
        assertEquals(0, second.size(4))
    }

    @Test
    fun `a scan should reread the source slot after swapping in overflow`() {
        val watches = NativeWatchLists(arrayOf(Clause(intArrayOf(0, 2)), Clause(intArrayOf(2, 4))), 6)
        val moved = packNativeWatch(2, 4)
        watches.append(2, moved)
        val start = watches.sourceStart(2)
        val capacity = watches.sourceCapacity(2, start)
        val last = watches.size(2, capacity) - 1

        watches[2, 0] = watches.scanSplitPosting(2, last, start, capacity)
        watches.removeLast(2)

        assertEquals(moved, watches.scanSplitPosting(2, 0, start, capacity))
    }

    @Test
    fun `a learned posting should carry its retirement epoch after moving into a source slot`() {
        val watches = NativeWatchLists(arrayOf(Clause(intArrayOf(0, 2, 4))), 6)
        val learned = packNativeWatch(1, 4)
        watches.append(0, learned)
        watches.setRetirementEpoch(0, 7)

        watches[0, 0] = watches[0, 1]
        watches.removeLast(0)

        assertEquals(7, watches.retirementEpoch(0))
    }

    @Test
    fun `empty overflow directories should release their reference capacity across page boundaries`() {
        val watches = NativeWatchLists(emptyArray(), 130)
        val before = watchMemory(watches)
        val survivor = packNativeWatch(0, 64)
        watches.append(62, survivor)
        watches.append(63, packNativeWatch(1, 64))
        watches.append(64, packNativeWatch(0, 63))
        val grown = watchMemory(watches)

        watches.removeLast(63)
        assertEquals(survivor, watches[62, 0])
        watches.removeLast(62)
        watches.truncateTo(64, 0)
        val released = watchMemory(watches)

        assertTrue(grown > before)
        assertEquals(before, released)
    }

    @Test
    fun `a reclaimable overflow posting should not protect its directory page`() {
        val watches = NativeWatchLists(emptyArray(), 130)
        val before = watchMemory(watches, "protectedReferenceSlots")

        watches.append(64, packNativeWatch(0, 63))

        assertEquals(before, watchMemory(watches, "protectedReferenceSlots"))
    }

    @Test
    fun `retiring a refilled source slot should use the existing watch sidecar`() {
        val watches = NativeWatchLists(arrayOf(Clause(intArrayOf(0, 256, 258))), 260)
        watches.removeLast(0)
        watches.append(0, packNativeWatch(1, 258))
        val before = watchMemory(watches, "ownedPrimitiveBytes")

        watches.markLearnedRetired(0)

        assertTrue(watches.holdsRetired(0))
        assertEquals(before, watchMemory(watches, "ownedPrimitiveBytes"))
    }

    @Test
    fun `contiguous postings retain order across tail pages and retirement compaction`() {
        val watches = NativeWatchLists(arrayOf(Clause(intArrayOf(0, 2))), 8)
        val learned = LongArray(33) { packNativeWatch(it + 1, 4) }
        watches.refreshBlocker(0, 0, packNativeWatch(0, 4))
        for (entry in learned) watches.append(0, entry, Long.MAX_VALUE)
        assertNotNull(watches.borrowContiguous(0))
        watches.setRetirementEpoch(0, 7)
        watches.markLearnedRetired(0)

        watches[0, 0] = watches[0, 15]
        watches[0, 1] = watches[0, 16]
        watches.truncateTo(0, 2)

        assertEquals(7, watches.retirementEpoch(0))
        assertTrue(watches.holdsRetired(0))
        assertContentEquals(learned.copyOfRange(14, 16), LongArray(watches.size(0)) { watches[0, it] })
        watches.truncateTo(0, 0)
        assertNull(watches.borrowContiguous(0))
        val reinserted = packNativeWatch(0, 6)
        watches.append(0, reinserted, Long.MAX_VALUE)
        assertEquals(reinserted, watches[0, 0])
    }

    @Test
    fun `contiguous promotion and growth charge relocation in addition to tail geometry`() {
        val seed = NativeWatchSeed(arrayOf(Clause(intArrayOf(0, 2))), 8)
        val sparse = NativeWatchLists(seed)
        val promoted = NativeWatchLists(seed)
        val source = packNativeWatch(0, 4)
        sparse.refreshBlocker(0, 0, source)
        promoted.refreshBlocker(0, 0, source)

        val sparseWork = (1..33).sumOf { sparse.append(0, packNativeWatch(it, 4)) }
        val promotedWork = (1..33).sumOf { promoted.append(0, packNativeWatch(it, 4), Long.MAX_VALUE) }

        assertTrue(promoted.materializationWork > 0L)
        assertEquals(sparseWork + promoted.materializationWork, promotedWork)
    }

    @Test
    fun `a list that outgrows its contiguous limit restores the split postings`() {
        val watches = NativeWatchLists(arrayOf(Clause(intArrayOf(0, 2))), 8)
        val entries = LongArray(NATIVE_POSTING_SIZE + 1) { packNativeWatch(it, 4) }
        watches.refreshBlocker(0, 0, entries[0])
        for (index in 1 until entries.lastIndex) watches.append(0, entries[index], Long.MAX_VALUE)
        assertEquals(NATIVE_POSTING_SIZE, assertNotNull(watches.borrowContiguous(0)).size)

        watches.append(0, entries.last(), Long.MAX_VALUE)

        assertNull(watches.borrowContiguous(0))
        assertContentEquals(entries, LongArray(watches.size(0)) { watches[0, it] })
        watches.truncateTo(0, 2)
        for (index in 2..12) watches.append(0, entries[index], Long.MAX_VALUE)
        assertNull(watches.borrowContiguous(0))
        watches.truncateTo(0, 0)
        for (index in 0..16) watches.append(0, entries[index], Long.MAX_VALUE)
        assertNotNull(watches.borrowContiguous(0))
    }

    @Test
    fun `promotion waits when its copy would spend unavailable work`() {
        val watches = NativeWatchLists(arrayOf(Clause(intArrayOf(0, 2))), 8)
        watches.refreshBlocker(0, 0, packNativeWatch(0, 4))
        for (handle in 1..15) watches.append(0, packNativeWatch(handle, 4), Long.MAX_VALUE)

        watches.append(0, packNativeWatch(16, 4), 1L)

        assertNull(watches.borrowContiguous(0))
        assertEquals(17, watches.size(0))
    }

    @Test
    fun `trimming a shrunken list waits for a funded copy`() {
        val watches = NativeWatchLists(arrayOf(Clause(intArrayOf(0, 2))), 8)
        val entries = LongArray(97) { packNativeWatch(it, 4) }
        watches.refreshBlocker(0, 0, entries[0])
        for (index in 1 until entries.size) watches.append(0, entries[index], Long.MAX_VALUE)
        watches.truncateTo(0, 20)
        val initialCapacity = assertNotNull(watches.borrowContiguous(0)).size

        assertEquals(0L, watches.trimAfterFalseSweep(0, 1L))
        assertEquals(initialCapacity, assertNotNull(watches.borrowContiguous(0)).size)
        assertTrue(watches.trimAfterFalseSweep(0, Long.MAX_VALUE) > 0L)

        assertTrue(assertNotNull(watches.borrowContiguous(0)).size < initialCapacity)
        assertContentEquals(entries.copyOf(20), LongArray(watches.size(0)) { watches[0, it] })
    }

    @Test
    fun `contiguous capacity includes tail geometry through release`() {
        val watches = NativeWatchLists(arrayOf(Clause(intArrayOf(0, 2))), 8)
        watches.refreshBlocker(0, 0, packNativeWatch(0, 4))
        for (handle in 1..16) watches.append(0, packNativeWatch(handle, 4), Long.MAX_VALUE)
        val metric = "sessionContiguousPostingBytes"
        val initial = watchMemory(watches, metric)

        for (handle in 17..32) watches.append(0, packNativeWatch(handle, 4), Long.MAX_VALUE)

        assertTrue(initial > 0L)
        assertEquals(initial + 2L * Int.SIZE_BYTES, watchMemory(watches, metric))
        watches.truncateTo(0, 0)
        assertEquals(0L, watchMemory(watches, metric))
    }

    @Test
    fun `copy on write replacement pages should allocate at 128 posting granularity`() {
        val clauses = Array(200) { Clause(intArrayOf(0, 2)) }
        val watches = NativeWatchLists(clauses, 4)

        val scratch = watches.prefixWriteScratchBytes(0, 0)
        watches.refreshBlocker(0, 0, packNativeWatch(0, 2))

        assertEquals(128L * Long.SIZE_BYTES, scratch)
    }

    private fun watchMemory(watches: NativeWatchLists, metric: String = "ownedReferenceSlots"): Long {
        val sample = SharingMemoryObservation(1_000L, 32, { false }, {})
        val memory = assertNotNull(sample.snapshot { watches.sharingMemory(sample) { false } }.completeValues)
        return memory.getValue(metric)
    }
}
