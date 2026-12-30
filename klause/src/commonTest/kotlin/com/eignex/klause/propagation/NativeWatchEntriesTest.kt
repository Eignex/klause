package com.eignex.klause.propagation

import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertTrue

class NativeWatchEntriesTest {
    @Test
    fun `a restored first page should accept new postings after its last entry is removed`() {
        for (initialSize in listOf(0, 1, 15)) {
            val entries = NativeWatchEntries(initialSize)
            entries.append(1L)
            entries.retainPageGeometry()
            val flat = LongArray(initialSize + 1)
            flat[initialSize] = 7L

            entries.restorePagePayload(flat, initialSize)
            assertEquals(7L, entries[0])
            entries.removeLast()
            entries.append(2L)
            entries.append(3L)
            entries[0] = 4L

            assertEquals(listOf(4L, 3L), List(entries.size) { entries[it] })
        }
    }

    @Test
    fun `posting values should survive growth across page boundaries`() {
        for (capacity in listOf(0, 1, 15, 16, 17, 31, 32, 33)) {
            val entries = NativeWatchEntries(capacity)

            repeat(65) { entries.append(it.toLong() shl 32 or (64 - it).toLong()) }

            assertEquals(List(65) { it.toLong() shl 32 or (64 - it).toLong() },
                List(entries.size) { entries[it] })
        }
    }

    @Test
    fun `removing the final posting in a page should release its primitive capacity`() {
        val entries = NativeWatchEntries()
        repeat(33) { entries.append(it.toLong()) }
        val before = entries.primitiveBytes

        entries.removeLast()

        assertEquals(32, entries.size)
        assertTrue(entries.primitiveBytes < before)
        assertEquals(List(32) { it.toLong() }, List(entries.size) { entries[it] })
    }

    @Test
    fun `truncation should release every page beyond the retained postings`() {
        val entries = NativeWatchEntries()
        repeat(65) { entries.append(it.toLong()) }

        entries.truncateTo(0)

        assertEquals(0, entries.size)
        assertEquals(NativeWatchEntries().primitiveBytes, entries.primitiveBytes)
    }

    @Test
    fun `truncation and regrowth should preserve entries across offsets and storage modes`() {
        for (initialSize in listOf(0, 1, 15)) {
            val entries = NativeWatchEntries(initialSize)
            val emptyBytes = entries.primitiveBytes
            repeat(257) { entries.append(it.toLong() * 3L + 1L) }
            val peakBytes = entries.primitiveBytes

            entries.truncateTo(1)
            assertEquals(1, entries.size)
            assertEquals(1L, entries[0])
            assertTrue(entries.primitiveBytes < peakBytes)

            for (index in 1 until 35) entries.append(index.toLong() * 5L + 2L)
            assertEquals(35, entries.size)
            assertEquals(1L, entries[0])
            for (index in 1 until 35) assertEquals(index.toLong() * 5L + 2L, entries[index])

            entries.retainPageGeometry()
            assertTrue(entries.replacesPostingPayload)
            repeat(222) { entries.append(0L) }
            entries.truncateTo(1)
            repeat(19) { entries.append(0L) }

            val flat = LongArray(initialSize + 20) { it.toLong() * 7L + 11L }
            entries.restorePagePayload(flat, initialSize)
            assertFalse(entries.replacesPostingPayload)
            assertEquals(20, entries.size)
            assertEquals(
                List(20) { (initialSize + it).toLong() * 7L + 11L },
                List(entries.size) { entries[it] },
            )

            entries.truncateTo(0)
            assertEquals(0, entries.size)
            assertEquals(emptyBytes, entries.primitiveBytes)

            repeat(17) { entries.append(it.toLong() + 100L) }
            assertEquals(List(17) { it.toLong() + 100L }, List(entries.size) { entries[it] })
        }
    }

    @Test
    fun `repeated truncation after a large peak should bound work by live pages in both storage modes`() {
        for (geometryOnly in listOf(false, true)) {
            val baseline = NativeWatchEntries(geometryOnly = geometryOnly)
            baseline.append(0L)
            baseline.append(1L)
            val samePageBound = baseline.truncationWork(1)
            repeat(15) { baseline.append(it.toLong() + 2L) }
            val crossPageBound = baseline.truncationWork(1)

            val entries = NativeWatchEntries(geometryOnly = geometryOnly)
            val emptyBytes = entries.primitiveBytes
            repeat(65_537) { entries.append(it.toLong()) }
            entries.truncateTo(1)

            repeat(256) { cycle ->
                entries.append(cycle.toLong() + 1L)
                val work = entries.truncationWork(1)
                entries.truncateTo(1)
                assertTrue(work <= samePageBound)
                assertEquals(1, entries.size)
            }

            repeat(16) { entries.append(it.toLong() + 1L) }
            val crossPageWork = entries.truncationWork(1)
            entries.truncateTo(1)
            assertTrue(crossPageWork <= crossPageBound)
            assertEquals(1, entries.size)
            if (!geometryOnly) assertEquals(0L, entries[0])

            entries.truncateTo(0)
            assertEquals(0, entries.size)
            assertEquals(emptyBytes, entries.primitiveBytes)
        }
    }

    @Test
    fun `later overflow pages should allocate full page capacity without intra-page growth copies`() {
        for (geometryOnly in listOf(false, true)) {
            val entries = NativeWatchEntries(geometryOnly = geometryOnly)
            repeat(16) { entries.append(it.toLong()) }
            entries.append(16L)
            val secondSlotWork = entries.append(17L)

            for (index in 18 until 32) {
                assertEquals(secondSlotWork, entries.append(index.toLong()))
            }
            if (!geometryOnly) {
                assertEquals(List(32) { it.toLong() }, List(entries.size) { entries[it] })
            }
        }
    }
}
