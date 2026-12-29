package com.eignex.klause.util

import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertTrue

class BinaryHeapSiftsTest {

    @Test
    fun `sifting into a large right leaf stays inside the heap`() {
        val leaf = 1 shl 30
        val parent = (leaf - 1) / 2
        val size = leaf + 1
        val swaps = mutableListOf<Pair<Int, Int>>()

        siftHeapDown(
            parent,
            size,
            precedes = { a, b ->
                assertTrue(a in 0 until size && b in 0 until size)
                a > b
            },
            swap = { a, b -> swaps.add(a to b) },
        )

        assertEquals(listOf(parent to leaf), swaps)
    }

    @Test
    fun `heap sort places every entry in ascending order`() {
        val entries = intArrayOf(5, 1, 4, 1, 9, 2, 6)

        heapSort(
            entries.size,
            follows = { a, b -> entries[a] > entries[b] },
            swap = { a, b -> entries[a] = entries[b].also { entries[b] = entries[a] } },
        )

        assertContentEquals(intArrayOf(1, 1, 2, 4, 5, 6, 9), entries)
    }
}
