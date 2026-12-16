package com.eignex.klause.localsearch

import kotlin.test.Test
import kotlin.test.assertContentEquals

class PackedClauseOccurrencesTest {
    @Test
    fun `a wide range should preserve every factor id`() {
        val first = ClausePostingPages.MAX_FACTORS - 128
        val expected = IntArray(128) { first + it }
        val builder = BooleanOccurrenceIndex.Builder(IntArray(1), IntArray(1), ClausePostingPages.MAX_FACTORS)
        for (factor in expected) builder.count(0, factor)
        sequence<LocalSearchProblem?> { with(builder) { allocate() } }.forEach { }
        for (factor in expected) builder.append(0, factor)
        val index = builder.build()

        assertContentEquals(expected, index.arrays[0])
    }

    @Test
    fun `scattered postings should preserve all factor id bits across pages`() {
        val pageSize = 1 shl 18
        val first = pageSize - 1
        val expected = intArrayOf(0x80f0ff, 0xfff0f0)
        val postings = ClausePostingPages(arrayOf(ByteArray(pageSize * 3), ByteArray(3)))
        for (i in expected.indices) postings[first + i] = expected[i]

        val observed = IntArray(expected.size)
        var next = 0
        postings.forEach(first, expected.size) { observed[next++] = it }

        assertContentEquals(expected, observed)
    }
}
