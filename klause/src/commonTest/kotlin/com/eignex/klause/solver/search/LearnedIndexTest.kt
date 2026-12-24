package com.eignex.klause.solver.search

import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNull

class LearnedIndexTest {
    @Test
    fun `deleting internal keys should preserve ordered lookups across rotations`() {
        val index = LearnedIndex<String>()
        for (key in listOf(4L, -2L, 8L, 0L, 6L, 10L, -4L, 2L)) index.put(key, key.toString())

        index.remove(4L)
        index.remove(-2L)
        index.remove(8L)

        assertEquals(5, index.size)
        assertNull(index[4L])
        assertEquals("2", index.next(0L))
        assertEquals("6", index.next(10L, descending = true))
        val retained = ArrayList<Long>()
        index.forEach { key, _ -> retained.add(key) }
        assertEquals(listOf(-4L, 0L, 2L, 6L, 10L), retained)
    }
}
