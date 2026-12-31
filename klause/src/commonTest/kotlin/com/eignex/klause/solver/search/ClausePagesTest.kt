package com.eignex.klause.solver.search

import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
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

    @Test
    fun `fillSlice should return live spans and decline released or out of range indices`() {
        val pages = ClausePages()
        pages.add(intArrayOf(2, 4, 6))
        pages.add(intArrayOf(8, 10))
        pages.release(0)
        val slice = ClauseLiteralSlice()

        assertFalse(pages.fillSlice(-1, slice))
        assertFalse(pages.fillSlice(0, slice))
        assertFalse(pages.fillSlice(2, slice))
        assertTrue(pages.fillSlice(1, slice))
        assertContentEquals(intArrayOf(8, 10), slice.data.copyOfRange(slice.start, slice.end))
    }

    @Test
    fun `compactRemap should release dropped clauses and relocate survivors contiguously`() {
        val pages = ClausePages(trackScan = true)
        repeat(70) { pages.add(intArrayOf(it * 2, it * 2 + 1, it * 2 + 2)) }
        val remap = IntArray(70) { -1 }
        remap[3] = 0
        remap[65] = 1
        remap[69] = 2
        val movedPairs = ArrayList<Pair<Int, Int>>()
        var work = 0L

        pages.compactRemap(remap, newCount = 3, charge = { work += it }) { from, to ->
            movedPairs.add(from to to)
        }

        assertEquals(3, pages.size)
        assertTrue(work > 0L)
        assertEquals(listOf(3 to 0, 65 to 1, 69 to 2), movedPairs)
        assertContentEquals(intArrayOf(6, 7, 8), pages[0])
        assertContentEquals(intArrayOf(130, 131, 132), pages[1])
        assertContentEquals(intArrayOf(138, 139, 140), pages[2])
    }

    @Test
    fun `staged pages should grow page zero geometrically and later pages in two steps`() {
        val pages = ClausePages(stagedPageGrowth = true)
        pages.add(intArrayOf(1, 2))
        assertEquals(1, pages.pageFor(0).lengths.size)

        repeat(63) { pages.add(intArrayOf(it + 3, it + 4)) }
        assertEquals(ClausePages.PAGE_SIZE, pages.pageFor(0).lengths.size)

        pages.add(intArrayOf(100, 101))
        val firstOffsets = pages.pageFor(64).offsets
        val firstLengths = pages.pageFor(64).lengths
        assertEquals(CLAUSE_PAGE_STAGED_INITIAL_ROWS, firstLengths.size)

        for (index in 65 until 64 + CLAUSE_PAGE_STAGED_INITIAL_ROWS) pages.add(intArrayOf(index, -index))
        assertTrue(pages.pageFor(64).offsets === firstOffsets)
        assertTrue(pages.pageFor(64).lengths === firstLengths)

        pages.add(intArrayOf(200, 201))
        val fullOffsets = pages.pageFor(64).offsets
        val fullLengths = pages.pageFor(64).lengths
        assertEquals(ClausePages.PAGE_SIZE, fullLengths.size)

        for (index in 64 + CLAUSE_PAGE_STAGED_INITIAL_ROWS + 1 until 128) pages.add(intArrayOf(index, -index))
        assertTrue(pages.pageFor(64).offsets === fullOffsets)
        assertTrue(pages.pageFor(64).lengths === fullLengths)
        assertContentEquals(intArrayOf(100, 101), pages[64])
        assertContentEquals(intArrayOf(200, 201), pages[64 + CLAUSE_PAGE_STAGED_INITIAL_ROWS])
        assertContentEquals(intArrayOf(127, -127), pages[127])
    }

    @Test
    fun `admission work should stay exact for geometric pages across growth and scan tracking`() {
        val plain = ClausePages()
        assertEquals(2L * 2L + 12L + (1L * 4L + 16L * 2L + 8L), plain.admissionWork(2))
        plain.add(intArrayOf(1, 2))
        assertEquals(2L * 2L + 12L + (2L * 4L + 1L * 2L + 4L), plain.admissionWork(2))
        plain.add(intArrayOf(3, 4))
        assertEquals(2L * 2L + 12L + (4L * 4L + 2L * 2L + 4L), plain.admissionWork(2))
        plain.add(intArrayOf(5, 6))
        assertEquals(2L * 2L + 12L, plain.admissionWork(2))

        val tracked = ClausePages(trackScan = true)
        assertEquals(2L * 2L + 12L + (1L * 6L + 16L * 2L + 8L), tracked.admissionWork(2))
        tracked.add(intArrayOf(1, 2))
        assertEquals(2L * 2L + 12L + (2L * 6L + 1L * 3L + 4L), tracked.admissionWork(2))
    }

    @Test
    fun `staged pages should price initial step growth step and post-trim regrowth accurately`() {
        val pages = ClausePages(stagedPageGrowth = true)
        repeat(ClausePages.PAGE_SIZE) { pages.add(intArrayOf(it, it + 1)) }

        val firstPageOneWork = pages.admissionWork(2)
        assertEquals(
            2L * 2L + 12L + 2L * 2L + (CLAUSE_PAGE_STAGED_INITIAL_ROWS * 4L + 16L * 2L + 8L),
            firstPageOneWork,
        )
        pages.add(intArrayOf(10, 20))
        assertEquals(2L * 2L + 12L, pages.admissionWork(2))

        repeat(CLAUSE_PAGE_STAGED_INITIAL_ROWS - 1) { pages.add(intArrayOf(it, it + 1)) }
        val stepToFullWork = pages.admissionWork(2)
        val expectedMetaGrowth = ClausePages.PAGE_SIZE * 4L + CLAUSE_PAGE_STAGED_INITIAL_ROWS * 2L + 4L
        val expectedSlabGrowth = 64L * 2L + 32L + 4L
        assertEquals(2L * 2L + 12L + expectedMetaGrowth + expectedSlabGrowth, stepToFullWork)
        pages.add(intArrayOf(30, 40))
        assertEquals(ClausePages.PAGE_SIZE, pages.pageFor(64).lengths.size)
        assertEquals(2L * 2L + 12L, pages.admissionWork(2))

        for (index in 65 until pages.size) pages.release(index)
        val trimWork = pages.trimTo(65)
        assertTrue(trimWork > 1L)
        assertEquals(1, pages.pageFor(64).lengths.size)

        val regrowToInitial = pages.admissionWork(2)
        assertEquals(
            2L * 2L + 12L + (CLAUSE_PAGE_STAGED_INITIAL_ROWS * 4L + 1L * 2L + 4L),
            regrowToInitial,
        )
        pages.add(intArrayOf(50, 60))
        assertEquals(CLAUSE_PAGE_STAGED_INITIAL_ROWS, pages.pageFor(64).lengths.size)
        assertContentEquals(intArrayOf(10, 20), pages[64])
        assertContentEquals(intArrayOf(50, 60), pages[65])
    }

    @Test
    fun `compaction and remapping should preserve survivors and staged regrowth across pages`() {
        val pages = ClausePages(stagedPageGrowth = true)
        repeat(192) { pages.add(intArrayOf(it, it + 1)) }
        val retained = BooleanArray(192) { it < 64 || (it >= 128 && it < 134) }
        val remap = IntArray(192) { -1 }
        var next = 0
        for (i in retained.indices) if (retained[i]) remap[i] = next++
        val budget = ReclamationPreparation(Long.MAX_VALUE, Long.MAX_VALUE, { false }, {})

        pages.prepareRemap(budget)
        pages.prepareRetainedRemap(budget, retained)
        var work = 0L
        pages.compactRemap(remap, newCount = next, charge = { work += it })

        assertEquals(70, pages.size)
        assertEquals(6, pages.pageFor(69).lengths.size)
        assertTrue(work > 0L)
        assertContentEquals(intArrayOf(128, 129), pages[64])
        assertContentEquals(intArrayOf(133, 134), pages[69])

        pages.add(intArrayOf(999, 1000))
        assertEquals(CLAUSE_PAGE_STAGED_INITIAL_ROWS, pages.pageFor(64).lengths.size)
        assertContentEquals(intArrayOf(999, 1000), pages[70])
    }

    @Test
    fun `moving into an empty page should charge the allocated metadata capacity`() {
        val geometric = ClausePages()
        repeat(129) { geometric.add(intArrayOf(it, it + 1)) }
        for (i in 64..127) geometric.release(i)

        val geometricWork = geometric.move(128, 64)
        assertEquals(32L + (1L * 4L + 16L * 2L + 8L) + 2L, geometricWork)

        val staged = ClausePages(stagedPageGrowth = true)
        repeat(129) { staged.add(intArrayOf(it, it + 1)) }
        for (i in 64..127) staged.release(i)

        val stagedWork = staged.move(128, 64)
        assertEquals(32L + (CLAUSE_PAGE_STAGED_INITIAL_ROWS * 4L + 16L * 2L + 8L) + 2L, stagedWork)
        assertEquals(CLAUSE_PAGE_STAGED_INITIAL_ROWS, staged.pageFor(64).lengths.size)
        assertContentEquals(intArrayOf(128, 129), staged[64])

        val forwardWork = staged.move(64, 64 + CLAUSE_PAGE_STAGED_INITIAL_ROWS)
        assertEquals(
            32L + (ClausePages.PAGE_SIZE * 4L + CLAUSE_PAGE_STAGED_INITIAL_ROWS * 2L + 4L),
            forwardWork,
        )
        assertEquals(ClausePages.PAGE_SIZE, staged.pageFor(64).lengths.size)
        assertContentEquals(intArrayOf(128, 129), staged[64 + CLAUSE_PAGE_STAGED_INITIAL_ROWS])
    }
}
