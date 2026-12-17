package com.eignex.klause.propagation

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.util.SharingMemoryObservation
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertNotNull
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

        watches[2, 0] = watches.scanPosting(2, last, start, capacity)
        watches.removeLast(2)

        assertEquals(moved, watches.scanPosting(2, 0, start, capacity))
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
    fun `release should recover the length storage of one group while another group holds postings`() {
        val watches = NativeWatchLists(emptyArray(), 130)
        watches.append(0, packNativeWatch(0, 64))
        watches.append(64, packNativeWatch(1, 0))
        val before = watchMemory(watches, "ownedPrimitiveBytes")

        watches.truncateTo(0, 0)

        assertTrue(before - watchMemory(watches, "ownedPrimitiveBytes") >= 64L * Int.SIZE_BYTES)
    }

    @Test
    fun `retiring a refilled source slot should use the existing watch sidecar`() {
        val watches = NativeWatchLists(arrayOf(Clause(intArrayOf(0, 256, 258))), 260)
        watches.removeLast(0)
        assertEquals(0, watches.size(0))
        watches.append(0, packNativeWatch(1, 258))
        val before = watchMemory(watches, "ownedPrimitiveBytes")

        watches.markLearnedRetired(0)

        assertTrue(watches.holdsRetired(0))
        assertEquals(before, watchMemory(watches, "ownedPrimitiveBytes"))
    }

    @Test
    fun `marking root retirement should leave the source length storage unallocated`() {
        val watches = NativeWatchLists(arrayOf(Clause(intArrayOf(63, 64))), 130)
        val before = watchMemory(watches, "ownedPrimitiveBytes")

        watches.markRootSourceRetired(63)

        assertTrue(watches.holdsRetired(63))
        assertTrue(watchMemory(watches, "ownedPrimitiveBytes") - before < 64L * Int.SIZE_BYTES)
        watches.clearRetired(63)
        assertEquals(before, watchMemory(watches, "ownedPrimitiveBytes"))
    }

    private fun watchMemory(watches: NativeWatchLists, metric: String = "ownedReferenceSlots"): Long {
        val sample = SharingMemoryObservation(1_000L, 32, { false }, {})
        val memory = assertNotNull(sample.snapshot { watches.sharingMemory(sample) { false } }.completeValues)
        return memory.getValue(metric)
    }
}
