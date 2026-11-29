package com.eignex.klause.presolve.linear

import kotlin.test.Test
import kotlin.test.assertContentEquals

class AffineOccurrenceIndexTest {
    @Test
    fun `swap removal should keep repeated occurrences in their expected slots`() {
        val index = AffineOccurrenceIndex(1)
        val ids = IntArray(70) { it + 2 }
        for (slot in intArrayOf(1, 34, 65, 69)) ids[slot] = 1
        for (id in ids) index.add(0, id)

        index.remove(0, 4)
        index.remove(0, 1)
        index.remove(0, 1)
        index.remove(0, 1)
        index.add(0, 1)
        index.remove(0, 1)

        val expected = ids.copyOf(66)
        expected[1] = 70
        expected[2] = 69
        expected[34] = 68
        assertContentEquals(expected, index[0].toIntArray())
    }

    @Test
    fun `clearing an indexed column should discard its old positions`() {
        val index = AffineOccurrenceIndex(1)
        repeat(40) { index.add(0, it) }

        index.clear(0)
        index.add(0, 100)
        index.remove(0, 0)

        assertContentEquals(intArrayOf(100), index[0].toIntArray())
    }
}
