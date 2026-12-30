package com.eignex.klause.solver.search

import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertTrue

class ClausePagesTest {
    @Test
    fun `a slab whose next doubling exceeds the array range should grow to the requested length`() {
        val current = 1_500_000_000

        assertEquals(current + 1, ClausePages.slabCapacityFor(current, current + 1))
    }

    @Test
    fun `admission should reject a combined live span outside the array range`() {
        val pages = ClausePages()
        pages.add(intArrayOf(2))

        assertFailsWith<IllegalArgumentException> { pages.admissionWork(Int.MAX_VALUE) }
    }

    @Test
    fun `admission should price repacking when only the unreclaimed span exceeds the array range`() {
        val pages = ClausePages()
        pages.add(intArrayOf(2))
        pages.add(intArrayOf(4))
        pages.release(0)

        val price = pages.pageFor(1).growthWork(2, Int.MAX_VALUE - 1)

        assertTrue(price > 0L)
    }

    @Test
    fun `remapping should defer when survivors from two pages cannot share a slab`() {
        val pages = ClausePages()
        repeat(65) { pages.add(intArrayOf(it)) }
        pages.pageFor(64).lengths[0] = Int.MAX_VALUE
        val retained = BooleanArray(65) { it == 0 || it == 64 }
        val budget = ReclamationPreparation(Long.MAX_VALUE, Long.MAX_VALUE, { false }, {})

        assertFailsWith<ReclamationPreparation.Deferred> { pages.prepareRetainedRemap(budget, retained) }
    }

    @Test
    fun `an emptied page should accept clauses again beside its neighbours`() {
        val pages = ClausePages()
        repeat(192) { pages.add(intArrayOf(it)) }
        val survivor = pages[128]
        for (index in 64..127) pages.release(index)
        pages.release(127)

        pages.move(128, 64)
        pages.addAt(65, intArrayOf(7, 9))

        assertContentEquals(survivor, pages[64])
        assertContentEquals(intArrayOf(7, 9), pages[65])
        assertEquals(0, pages.length(127))
        assertEquals(0, pages.length(128))
        assertEquals(63, pages[63][0])
    }

    @Test
    fun `trimming should keep every survivor readable and let the store grow again`() {
        val pages = ClausePages()
        repeat(64 * 20) { pages.add(intArrayOf(it, it + 1)) }
        for (index in 3 until pages.size) pages.release(index)

        pages.trimTo(3)
        repeat(64 * 5) { pages.add(intArrayOf(-it)) }

        for (index in 0 until 3) assertContentEquals(intArrayOf(index, index + 1), pages[index])
        assertEquals(3 + 64 * 5, pages.size)
        assertEquals(-(64 * 5 - 1), pages[pages.size - 1][0])
    }
}
