package com.eignex.klause.propagation

import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue

class NativeWatchEntriesTest {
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
}
