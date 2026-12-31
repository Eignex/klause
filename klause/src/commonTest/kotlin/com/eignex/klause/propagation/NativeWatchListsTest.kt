package com.eignex.klause.propagation

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.solver.search.packWatchPosting
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertNotNull
import kotlin.test.assertNotSame
import kotlin.test.assertNull
import kotlin.test.assertSame
import kotlin.test.assertTrue

class NativeWatchListsTest {
    private fun packNativeWatch(handle: Int, blocker: Int, binary: Boolean = false): Long =
        packWatchPosting(blocker, handle, binary)

    @Test
    fun `initial postings should follow source order through units and descending pairs`() {
        val watches = NativeWatchLists(arrayOf(
            Clause(intArrayOf(4, 0)),
            Clause(intArrayOf(0)),
            Clause(intArrayOf(2, 0, 4)),
        ), 6)

        val entries = LongArray(watches.size(0)) { watches[0, it] }

        assertContentEquals(longArrayOf(packNativeWatch(0, 4, binary = true), packNativeWatch(2, 2)), entries)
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

        assertContentEquals(
            longArrayOf(packNativeWatch(1, 6, binary = true)),
            LongArray(first.size(0)) { first[0, it] },
        )
        assertContentEquals(
            longArrayOf(packNativeWatch(0, 2), packNativeWatch(1, 6, binary = true)),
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
        val size = watches.sizeForScan(2, capacity)
        assertNull(watches.replacementPage(start))

        watches.swapRemoveScanned(2, 0, size, capacity, watches.borrowContiguous(2))

        val page = assertNotNull(watches.replacementPage(start))
        assertEquals(moved, page[start and NATIVE_REPLACEMENT_MASK] and Long.MAX_VALUE)
        assertNull(watches.borrowOverflow(2))
    }

    @Test
    fun `a scan should move the last posting across overflow pages`() {
        for (budget in listOf(0L, Long.MAX_VALUE)) {
            val watches = NativeWatchLists(emptyArray(), 6)
            val entries = LongArray(33) { packNativeWatch(it, 4) }
            for (entry in entries) watches.append(2, entry, budget)

            watches.swapRemoveScanned(2, 1, watches.sizeForScan(2), 0, watches.borrowContiguous(2))

            val expected = entries.copyOf(32)
            expected[1] = entries.last()
            assertContentEquals(expected, LongArray(watches.size(2)) { watches[2, it] })
        }
    }

    @Test
    fun `a retired learned posting should stay flagged after moving into a source slot`() {
        val watches = NativeWatchLists(arrayOf(Clause(intArrayOf(0, 2, 4))), 6)
        val learned = packNativeWatch(1, 4)
        watches.append(0, learned)
        watches.markLearnedRetired(0)

        watches[0, 0] = watches[0, 1]
        watches.removeLast(0)

        assertTrue(watches.sizeForScan(0) < 0)
    }

    @Test
    fun `retirement should follow each literal through directory and last page growth`() {
        val watches = NativeWatchLists(emptyArray(), 64)
        watches.append(63, packNativeWatch(0, 0))
        watches.markLearnedRetired(63)

        watches.growLiterals(66)
        watches.append(64, packNativeWatch(1, 0))
        watches.markLearnedRetired(64)
        watches.growLiterals(130)
        assertEquals(-1, watches.sizeForScan(64))
        watches.clearLearnedRetired(64)

        assertEquals(-1, watches.sizeForScan(63))
        assertEquals(1, watches.sizeForScan(64))
    }

    @Test
    fun `reusing an empty tail should leave neighbouring retirement flags alone`() {
        val watches = NativeWatchLists(emptyArray(), 66)
        watches.append(62, packNativeWatch(0, 0))
        watches.append(63, packNativeWatch(1, 0))
        watches.markLearnedRetired(62)
        watches.markLearnedRetired(63)

        watches.removeLast(63)
        watches.append(63, packNativeWatch(2, 0))

        assertEquals(-1, watches.sizeForScan(62))
        assertEquals(1, watches.sizeForScan(63))
    }

    @Test
    fun `empty overflow directories should preserve a neighbouring posting across page boundaries`() {
        val watches = NativeWatchLists(emptyArray(), 130)
        val survivor = packNativeWatch(0, 64)
        watches.append(62, survivor)
        watches.append(63, packNativeWatch(1, 64))
        watches.append(64, packNativeWatch(0, 63))

        watches.removeLast(63)
        watches.truncateTo(64, 0)

        assertEquals(1, watches.size(62))
        assertEquals(survivor, watches[62, 0])
    }

    @Test
    fun `contiguous postings retain order across tail pages and retirement compaction`() {
        val watches = NativeWatchLists(arrayOf(Clause(intArrayOf(0, 2))), 8)
        val learned = LongArray(33) { packNativeWatch(it + 1, 4) }
        watches.refreshBlocker(0, 0, packNativeWatch(0, 4))
        for (entry in learned) watches.append(0, entry, Long.MAX_VALUE)
        assertNotNull(watches.borrowContiguous(0))
        watches.markLearnedRetired(0)

        watches[0, 0] = watches[0, 15]
        watches[0, 1] = watches[0, 16]
        watches.truncateTo(0, 2)

        assertTrue(watches.sizeForScan(0) < 0)
        assertContentEquals(learned.copyOfRange(14, 16), LongArray(watches.size(0)) { watches[0, it] })
        watches.truncateTo(0, 0)
        assertNull(watches.borrowContiguous(0))
        val reinserted = packNativeWatch(0, 6)
        watches.append(0, reinserted, Long.MAX_VALUE)
        assertEquals(reinserted, watches[0, 0])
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
    fun `oscillating a promoted list inside its hysteresis band should not trim or recopy`() {
        val watches = NativeWatchLists(arrayOf(Clause(intArrayOf(0, 2))), 8)
        val entries = LongArray(97) { packNativeWatch(it, 4) }
        watches.refreshBlocker(0, 0, entries[0])
        for (index in 1 until entries.size) watches.append(0, entries[index], Long.MAX_VALUE)
        watches.truncateTo(0, 20)
        assertTrue(watches.trimAfterFalseSweep(0, Long.MAX_VALUE) > 0L)
        val backing = assertNotNull(watches.borrowContiguous(0))
        val trimsBefore = watches.trimmedLists
        val workBefore = watches.materializationWork

        repeat(16) {
            for (index in 20 until 50) watches.append(0, entries[index], Long.MAX_VALUE)
            watches.truncateTo(0, 20)
            assertEquals(0L, watches.trimAfterFalseSweep(0, Long.MAX_VALUE))
        }

        assertSame(backing, watches.borrowContiguous(0))
        assertEquals(trimsBefore, watches.trimmedLists)
        assertEquals(workBefore, watches.materializationWork)
        assertContentEquals(entries.copyOf(20), LongArray(watches.size(0)) { watches[0, it] })
    }

    @Test
    fun `growing a promoted list to full capacity should double on each reallocation`() {
        val watches = NativeWatchLists(arrayOf(Clause(intArrayOf(0, 2))), 8)
        watches.refreshBlocker(0, 0, packNativeWatch(0, 4))
        val capacities = ArrayList<Int>()
        var lastFlat: LongArray? = null

        for (index in 1 until NATIVE_POSTING_SIZE) {
            watches.append(0, packNativeWatch(index, 4), Long.MAX_VALUE)
            val current = watches.borrowContiguous(0)
            if (current != null && current !== lastFlat) {
                capacities.add(current.size)
                lastFlat = current
            }
        }

        assertEquals(NATIVE_POSTING_SIZE, assertNotNull(lastFlat).size)
        assertTrue(capacities.size >= 2)
        for (i in 1 until capacities.size) {
            assertEquals(minOf(NATIVE_POSTING_SIZE, capacities[i - 1] * 2), capacities[i])
        }
    }

    @Test
    fun `split scan should read prefix and grown overflow postings in order`() {
        val clauses = arrayOf(
            Clause(intArrayOf(0, 2)),
            Clause(intArrayOf(0, 4, 6)),
        )
        val seed = NativeWatchSeed(clauses, 8)
        val watches = NativeWatchLists(seed)
        val overflow = LongArray(25) { packNativeWatch(it + 2, 6) }
        for (entry in overflow) watches.append(0, entry)
        val start = watches.sourceStart(0)
        val capacity = watches.sourceCapacity(0, start)
        val size = watches.sizeForScan(0, capacity)

        assertNull(watches.borrowContiguous(0))
        assertNull(watches.replacementPage(start))
        val handlePage = seed.handlePage(start)
        val overflowArr = assertNotNull(watches.borrowOverflow(0))
        val scanned = LongArray(size) { idx ->
            if (idx < capacity) {
                val h = handlePage[(start + idx) and NATIVE_POSTING_MASK]
                val row = clauses[h].literals
                packNativeWatch(h, if (row[0] == 0) row[1] else row[0], binary = row.size == 2)
            } else {
                overflowArr[idx - capacity]
            }
        }

        val expected = longArrayOf(
            packNativeWatch(0, 2, binary = true),
            packNativeWatch(1, 4),
        ) + overflow
        assertContentEquals(expected, scanned)
    }

    @Test
    fun `swap removing across split prefix and overflow should preserve remaining postings and retirement`() {
        val watches = NativeWatchLists(arrayOf(
            Clause(intArrayOf(0, 2)),
            Clause(intArrayOf(0, 4)),
        ), 8)
        val firstOverflow = packNativeWatch(2, 6)
        val secondOverflow = packNativeWatch(3, 6)
        watches.append(0, firstOverflow)
        watches.append(0, secondOverflow)
        watches.markLearnedRetired(0)
        watches.clearLearnedRetired(0)
        val start = watches.sourceStart(0)
        val capacity = watches.sourceCapacity(0, start)
        val flat = watches.borrowContiguous(0)
        assertNull(flat)

        watches.swapRemoveScanned(0, 2, 4, capacity, flat)
        assertEquals(3, watches.size(0))
        assertEquals(secondOverflow, assertNotNull(watches.borrowOverflow(0))[0])

        watches.markLearnedRetired(0)
        watches.swapRemoveScanned(0, 0, 3, capacity, flat)
        assertEquals(2, watches.size(0))
        assertTrue(watches.sizeForScan(0, capacity) < 0)
        assertNull(watches.borrowOverflow(0))
        assertEquals(secondOverflow, watches[0, 0])
        assertEquals(packNativeWatch(1, 4, binary = true), watches[0, 1])

        watches.swapRemoveScanned(0, 0, 2, capacity, flat)
        assertEquals(1, watches.size(0))
        assertEquals(1, watches.sizeForScan(0, capacity))
        assertEquals(packNativeWatch(1, 4, binary = true), watches[0, 0])
    }

    @Test
    fun `truncating an unpromoted split list should compact overflow and release empty storage`() {
        val watches = NativeWatchLists(arrayOf(Clause(intArrayOf(0, 2))), 8)
        val added = LongArray(40) { packNativeWatch(it + 1, 4) }
        for (entry in added) watches.append(0, entry)
        watches.markLearnedRetired(0)

        watches.truncateTo(0, 3)

        assertTrue(watches.sizeForScan(0) < 0)
        assertContentEquals(
            longArrayOf(packNativeWatch(0, 2, binary = true), added[0], added[1]),
            LongArray(watches.size(0)) { watches[0, it] },
        )

        watches.truncateTo(0, 1)

        assertEquals(1, watches.sizeForScan(0))
        assertNull(watches.borrowOverflow(0))
        assertContentEquals(
            longArrayOf(packNativeWatch(0, 2, binary = true)),
            LongArray(watches.size(0)) { watches[0, it] },
        )
    }

    @Test
    fun `zero capacity overflow should borrow directly and trim after a large peak`() {
        val watches = NativeWatchLists(emptyArray(), 8)
        val peakSize = NATIVE_POSTING_SIZE + 1
        val entries = LongArray(peakSize) { packNativeWatch(it, 4) }
        for (entry in entries) watches.append(2, entry, Long.MAX_VALUE)
        val peak = assertNotNull(watches.borrowContiguous(2))
        assertTrue(peak.size >= peakSize)

        watches.truncateTo(2, 10)
        val shrunk = assertNotNull(watches.borrowContiguous(2))
        assertTrue(shrunk.size < peak.size)
        assertContentEquals(entries.copyOf(10), LongArray(watches.size(2)) { watches[2, it] })

        for (index in 10 until peakSize) watches.append(2, entries[index], Long.MAX_VALUE)
        val repeaked = assertNotNull(watches.borrowContiguous(2))
        repeat(peakSize - 10) { watches.removeLast(2) }
        assertTrue(watches.trimAfterFalseSweep(2, Long.MAX_VALUE) > 0L)
        val trimmed = assertNotNull(watches.borrowContiguous(2))
        assertTrue(trimmed.size < repeaked.size)
        assertEquals(0L, watches.trimAfterFalseSweep(2, Long.MAX_VALUE))
        assertContentEquals(entries.copyOf(10), LongArray(watches.size(2)) { watches[2, it] })
    }

    @Test
    fun `first tail on a holder page should charge setup work until the page empties`() {
        val watches = NativeWatchLists(emptyArray(), 130)

        val firstPageWork = watches.append(64, packNativeWatch(0, 0))
        val siblingWork = watches.append(65, packNativeWatch(1, 0))
        watches.removeLast(64)
        val whileOccupiedWork = watches.append(66, packNativeWatch(2, 0))
        watches.removeLast(65)
        watches.removeLast(66)
        val afterEmptyWork = watches.append(64, packNativeWatch(3, 0))

        assertTrue(firstPageWork > siblingWork)
        assertEquals(siblingWork, whileOccupiedWork)
        assertEquals(firstPageWork, afterEmptyWork)
    }

    @Test
    fun `overflow append work should charge expansion once without oscillating on shrinks`() {
        val watches = NativeWatchLists(emptyArray(), 8)
        for (i in 0 until NATIVE_WATCH_FIRST_PAGE_INITIAL_SIZE) {
            watches.append(0, packNativeWatch(i, 2))
        }

        val expandWork = watches.append(0, packNativeWatch(NATIVE_WATCH_FIRST_PAGE_INITIAL_SIZE, 2))
        val interiorWork = watches.append(0, packNativeWatch(NATIVE_WATCH_FIRST_PAGE_INITIAL_SIZE + 1, 2))
        watches.removeLast(0)
        watches.removeLast(0)
        val regrowWork = watches.append(0, packNativeWatch(NATIVE_WATCH_FIRST_PAGE_INITIAL_SIZE, 2))

        assertTrue(expandWork > interiorWork)
        assertEquals(interiorWork, regrowWork)
    }

    @Test
    fun `removal work should distinguish plain prefix learned prefix and overflow boundaries`() {
        val watches = NativeWatchLists(arrayOf(Clause(intArrayOf(0, 2)), Clause(intArrayOf(0, 4))), 130)
        val basePrefixWork = watches.removalWork(0)

        watches.removeLast(0)
        watches.append(0, packNativeWatch(2, 4))
        val learnedPrefixWork = watches.removalWork(0)

        watches.append(0, packNativeWatch(3, 4))
        val lastOverflowWork = watches.removalWork(0)

        watches.append(0, packNativeWatch(4, 4))
        val interiorOverflowWork = watches.removalWork(0)

        assertTrue(learnedPrefixWork > basePrefixWork)
        assertTrue(interiorOverflowWork > basePrefixWork)
        assertTrue(lastOverflowWork > interiorOverflowWork)
    }

    @Test
    fun `truncation work should grow with released overflow blocks and stay minimal for plain prefixes`() {
        val watches = NativeWatchLists(arrayOf(Clause(intArrayOf(0, 2)), Clause(intArrayOf(0, 4))), 130)
        val plainWork = watches.truncationWork(0, 1)

        for (i in 0 until 40) watches.append(0, packNativeWatch(i + 2, 6))
        val partialBlockWork = watches.truncationWork(0, 20)
        val fullReleaseWork = watches.truncationWork(0, 2)

        assertTrue(partialBlockWork > plainWork)
        assertTrue(fullReleaseWork > partialBlockWork)
    }

    @Test
    fun `holder page tracking should stay consistent across literal growth and direct prefix writes`() {
        val watches = NativeWatchLists(arrayOf(Clause(intArrayOf(0, 2))), 32)
        watches.append(0, packNativeWatch(1, 2))
        watches.growLiterals(130)

        val siblingOnFirstPage = watches.append(1, packNativeWatch(2, 2))
        val firstOnSecondPage = watches.append(64, packNativeWatch(3, 2))
        assertTrue(firstOnSecondPage > siblingOnFirstPage)

        watches.truncateTo(64, 0)
        watches[0, 0] = packNativeWatch(4, 2)
        watches.removeLast(0)
        watches.removeLast(0)
        watches.removeLast(1)

        val reopenedFirstPage = watches.append(3, packNativeWatch(5, 2))
        assertEquals(firstOnSecondPage, reopenedFirstPage)
    }

    @Test
    fun `logical directory growth should charge at unaligned block boundaries once per tail lifetime`() {
        val watches = NativeWatchLists(arrayOf(Clause(intArrayOf(0, 2)), Clause(intArrayOf(0, 4))), 8)
        for (i in 0 until 14) watches.append(0, packNativeWatch(i + 2, 6))

        // With source capacity 2, overflow index 14 opens logical page 1 while the flat array stays size 16.
        val firstSecondBlockWork = watches.append(0, packNativeWatch(16, 6))
        watches.removeLast(0)
        val reopenedSecondBlockWork = watches.append(0, packNativeWatch(17, 6))

        assertTrue(firstSecondBlockWork > reopenedSecondBlockWork)

        watches.truncateTo(0, 2)
        for (i in 0 until 14) watches.append(0, packNativeWatch(i + 18, 6))
        val afterTailResetWork = watches.append(0, packNativeWatch(32, 6))

        assertEquals(firstSecondBlockWork, afterTailResetWork)
    }

    @Test
    fun `source handle pages should span multi page prefixes for plain and compact seeds`() {
        val count = NATIVE_POSTING_SIZE + NATIVE_REPLACEMENT_SIZE + 17
        val clauses = Array(count) { idx -> Clause(intArrayOf(0, 2 + 2 * (idx and 15))) }
        for (shared in listOf(false, true)) {
            val seed = NativeWatchSeed(clauses, 36, shared = shared)
            val watches = NativeWatchLists(seed)
            val start = watches.sourceStart(0)
            val capacity = watches.sourceCapacity(0, start)
            assertEquals(count, capacity)
            assertEquals(shared, seed.isCompact)

            var wi = 0
            while (wi < capacity) {
                val offset = start + wi
                assertNull(watches.replacementPage(offset))
                val repSlot = offset and NATIVE_REPLACEMENT_MASK
                val spanEnd = minOf(capacity, wi + (NATIVE_REPLACEMENT_SIZE - repSlot))
                val handlePage = seed.handlePage(offset)
                val handleBias = (offset and NATIVE_POSTING_MASK) - wi
                while (wi < spanEnd) {
                    val slot = wi + handleBias
                    val handle = if (seed.isCompact) readCompactPostingHandle(handlePage, slot) else handlePage[slot]
                    assertEquals(wi, handle, "shared=$shared wi=$wi")
                    wi++
                }
            }
        }
    }

    @Test
    fun `lazy replacement pages should allocate only the mutated page and leave siblings null`() {
        val count = NATIVE_REPLACEMENT_SIZE * 2 + 10
        val clauses = Array(count) { idx -> Clause(intArrayOf(0, 2 + 2 * (idx and 7))) }
        val watches = NativeWatchLists(NativeWatchSeed(clauses, 20, shared = true))
        val start = watches.sourceStart(0)
        val mutatedIndex = NATIVE_REPLACEMENT_SIZE + 3
        val replacement = packNativeWatch(count, 4)

        watches[0, mutatedIndex] = replacement

        assertNull(watches.replacementPage(start))
        val page = assertNotNull(watches.replacementPage(start + mutatedIndex))
        assertEquals(replacement, page[(start + mutatedIndex) and NATIVE_REPLACEMENT_MASK] and Long.MAX_VALUE)
        assertEquals(0L, page[(start + NATIVE_REPLACEMENT_SIZE) and NATIVE_REPLACEMENT_MASK])
        assertNull(watches.replacementPage(start + NATIVE_REPLACEMENT_SIZE * 2))
        assertEquals(packNativeWatch(NATIVE_REPLACEMENT_SIZE, 2, binary = true), watches[0, NATIVE_REPLACEMENT_SIZE])
        assertTrue(page[(start + NATIVE_REPLACEMENT_SIZE) and NATIVE_REPLACEMENT_MASK] < 0L)
    }

    @Test
    fun `repeated empty and reopen of short overflow tails should reuse pooled arrays in lifo order`() {
        val watches = NativeWatchLists(arrayOf(Clause(intArrayOf(0, 2)), Clause(intArrayOf(0, 4))), 8)
        val capacity = watches.sourceCapacity(0, watches.sourceStart(0))
        watches.append(0, packNativeWatch(2, 6))
        watches.append(2, packNativeWatch(3, 6))
        val firstTail = assertNotNull(watches.borrowOverflow(0))
        val secondTail = assertNotNull(watches.borrowOverflow(2))

        watches.swapRemoveScanned(0, capacity, capacity + 1, capacity, watches.borrowContiguous(0))
        watches.removeLast(2)
        assertNull(watches.borrowOverflow(0))
        assertNull(watches.borrowOverflow(2))

        val reopenedZero = packNativeWatch(4, 6)
        val reopenedTwo = packNativeWatch(5, 6)
        watches.append(0, reopenedZero)
        watches.append(2, reopenedTwo)

        assertSame(secondTail, watches.borrowOverflow(0))
        assertSame(firstTail, watches.borrowOverflow(2))
        assertEquals(reopenedZero, watches[0, capacity])
        assertEquals(reopenedTwo, watches[2, 1])
    }

    @Test
    fun `growing a short overflow tail should recycle its initial backing array`() {
        val watches = NativeWatchLists(emptyArray(), 8)
        watches.append(0, packNativeWatch(0, 4))
        val initialTail = assertNotNull(watches.borrowOverflow(0))
        for (i in 1..NATIVE_WATCH_FIRST_PAGE_INITIAL_SIZE) {
            watches.append(0, packNativeWatch(i, 4))
        }
        assertNotSame(initialTail, watches.borrowOverflow(0))

        val entry = packNativeWatch(99, 6)
        watches.append(2, entry)

        assertSame(initialTail, watches.borrowOverflow(2))
        assertEquals(entry, watches[2, 0])
    }

    @Test
    fun `spare overflow tail pool should stay bounded at its limit`() {
        val extra = 4
        val litCount = (NATIVE_WATCH_SPARE_TAIL_LIMIT + extra) * 2
        val watches = NativeWatchLists(emptyArray(), litCount)
        val released = ArrayList<LongArray>()
        for (i in 0 until NATIVE_WATCH_SPARE_TAIL_LIMIT + extra) {
            watches.append(i, packNativeWatch(i, 0))
            released.add(assertNotNull(watches.borrowOverflow(i)))
        }
        for (i in 0 until NATIVE_WATCH_SPARE_TAIL_LIMIT + extra) {
            watches.removeLast(i)
            assertNull(watches.borrowOverflow(i))
        }

        for (i in NATIVE_WATCH_SPARE_TAIL_LIMIT - 1 downTo 0) {
            watches.append(i, packNativeWatch(i + 100, 0))
            assertSame(released[i], watches.borrowOverflow(i))
        }
        watches.append(NATIVE_WATCH_SPARE_TAIL_LIMIT, packNativeWatch(999, 0))
        val fresh = assertNotNull(watches.borrowOverflow(NATIVE_WATCH_SPARE_TAIL_LIMIT))
        for (dropped in NATIVE_WATCH_SPARE_TAIL_LIMIT until released.size) {
            assertNotSame(released[dropped], fresh)
        }
    }

    @Test
    fun `releasing an oversized overflow tail should not pool it`() {
        val watches = NativeWatchLists(emptyArray(), 8)
        val count = NATIVE_WATCH_FIRST_PAGE_INITIAL_SIZE + 1
        for (i in 0 until count) watches.append(0, packNativeWatch(i, 0))
        val oversized = assertNotNull(watches.borrowOverflow(0))
        assertTrue(oversized.size > NATIVE_WATCH_FIRST_PAGE_INITIAL_SIZE)
        watches.append(2, packNativeWatch(count, 0))

        for (i in count downTo 1) {
            watches.swapRemoveScanned(0, 0, i, 0, oversized)
        }
        assertNull(watches.borrowOverflow(0))

        watches.append(4, packNativeWatch(count + 1, 0))
        val reopened = assertNotNull(watches.borrowOverflow(4))
        assertNotSame(oversized, reopened)
        assertEquals(NATIVE_WATCH_FIRST_PAGE_INITIAL_SIZE, reopened.size)
    }
}
