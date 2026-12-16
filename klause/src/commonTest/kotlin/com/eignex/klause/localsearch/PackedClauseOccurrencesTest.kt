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
        sequence<LocalSearchProblem?> { with(builder) { finish() } }.forEach { }
        val index = builder.build()

        assertContentEquals(expected, index.arrays[0])
    }

    @Test
    fun `scattered postings should preserve all factor id bits across pages`() {
        val pageSize = 1 shl 16
        val first = pageSize - 1
        val expected = intArrayOf(0x80f0ff, 0xfff0f0)
        val postings = ClausePostingPages(arrayOf(ByteArray(pageSize), ByteArray(5)))
        for (i in expected.indices) postings.writeAbsolute(first + i * ClausePostingPages.ABSOLUTE_BYTES, expected[i])

        val observed = IntArray(expected.size)
        var next = 0
        postings.forEach(first, expected.size) { observed[next++] = it }

        assertContentEquals(expected, observed)
    }

    @Test
    fun `gap rows should preserve sorted unique postings`() {
        val builder = BooleanOccurrenceIndex.Builder(IntArray(3), IntArray(3), ClausePostingPages.MAX_FACTORS)
        val factors = intArrayOf(2, 2, 16400, 16401, 16402)
        for (factor in factors) {
            builder.count(0, factor)
            if (factor != 16402) builder.count(2, factor)
        }
        builder.count(1, 0)
        sequence<LocalSearchProblem?> { with(builder) { allocate() } }.forEach { }
        for (factor in factors) {
            builder.append(0, factor)
            if (factor != 16402) builder.append(2, factor)
        }
        builder.append(1, 0)
        sequence<LocalSearchProblem?> { with(builder) { finish() } }.forEach { }
        val index = builder.build()

        assertContentEquals(intArrayOf(2, 16400, 16401), index.arrays[2])
    }

    @Test
    fun `gap iterator should read a factor id across a page boundary`() {
        val pageSize = 1 shl 16
        val first = pageSize - 1
        val postings = ClausePostingPages(arrayOf(ByteArray(pageSize), ByteArray(4)))
        val second = postings.writeGap(first, 0x80f0ff)
        postings.writeGap(second, 1)

        val observed = PackedPostingSlice(postings, first, -2).iterator().asSequence().toList()

        assertContentEquals(intArrayOf(0x80f0ff, 0x80f100), observed.toIntArray())
    }
}
