package com.eignex.klause.util

import kotlin.test.Test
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
}
