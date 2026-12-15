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
        val before = watchReferenceSlots(watches)
        watches.append(63, packNativeWatch(0, 64))
        watches.append(64, packNativeWatch(0, 63))
        val grown = watchReferenceSlots(watches)

        watches.removeLast(63)
        watches.truncateTo(64, 0)
        val released = watchReferenceSlots(watches)

        assertTrue(grown > before)
        assertEquals(before, released)
    }

    private fun watchReferenceSlots(watches: NativeWatchLists): Long {
        val sample = SharingMemoryObservation(1_000L, 32, { false }, {})
        val memory = assertNotNull(sample.snapshot { watches.sharingMemory(sample) { true } }.completeValues)
        return memory.getValue("ownedReferenceSlots")
    }
}
