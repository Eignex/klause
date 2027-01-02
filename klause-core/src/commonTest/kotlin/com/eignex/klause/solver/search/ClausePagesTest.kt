package com.eignex.klause.solver.search

import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertTrue

class ClausePagesTest {
    @Test
    fun `admission should reject a combined live span outside the array range`() {
        val pages = ClausePages()
        pages.add(intArrayOf(2))

        assertFailsWith<IllegalArgumentException> { pages.admissionWork(Int.MAX_VALUE) }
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
    fun `staged pages should charge growth at creation the full-page step and post-trim regrowth`() {
        val geometric = ClausePages()
        val staged = ClausePages(stagedPageGrowth = true)
        repeat(ClausePages.PAGE_SIZE) {
            geometric.add(intArrayOf(it, it + 1))
            staged.add(intArrayOf(it, it + 1))
        }

        val geometricFirst = geometric.admissionWork(2)
        val stagedFirst = staged.admissionWork(2)
        assertTrue(stagedFirst > geometricFirst)
        staged.add(intArrayOf(10, 20))
        val stagedSteady = staged.admissionWork(2)
        assertTrue(stagedFirst > stagedSteady)

        repeat(CLAUSE_PAGE_STAGED_INITIAL_ROWS - 1) { staged.add(intArrayOf(it, it + 1)) }
        val stepToFullWork = staged.admissionWork(2)
        assertTrue(stepToFullWork > stagedSteady)
        staged.add(intArrayOf(30, 40))
        assertEquals(ClausePages.PAGE_SIZE, staged.pageFor(64).lengths.size)
        assertEquals(stagedSteady, staged.admissionWork(2))

        for (index in 65 until staged.size) staged.release(index)
        val trimWork = staged.trimTo(65)
        assertTrue(trimWork > 1L)
        assertEquals(1, staged.pageFor(64).lengths.size)

        val regrowWork = staged.admissionWork(2)
        assertTrue(regrowWork > stagedSteady)
        staged.add(intArrayOf(50, 60))
        assertEquals(CLAUSE_PAGE_STAGED_INITIAL_ROWS, staged.pageFor(64).lengths.size)
        assertContentEquals(intArrayOf(10, 20), staged[64])
        assertContentEquals(intArrayOf(50, 60), staged[65])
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
    fun `moving into an empty page should reflect staged allocation and forward in-page growth`() {
        val geometric = ClausePages()
        repeat(129) { geometric.add(intArrayOf(it, it + 1)) }
        for (i in 64..127) geometric.release(i)
        val geometricWork = geometric.move(128, 64)

        val staged = ClausePages(stagedPageGrowth = true)
        repeat(129) { staged.add(intArrayOf(it, it + 1)) }
        for (i in 64..127) staged.release(i)
        val stagedWork = staged.move(128, 64)

        assertTrue(stagedWork > geometricWork)
        assertEquals(CLAUSE_PAGE_STAGED_INITIAL_ROWS, staged.pageFor(64).lengths.size)
        assertContentEquals(intArrayOf(128, 129), staged[64])

        val forwardGrowWork = staged.move(64, 64 + CLAUSE_PAGE_STAGED_INITIAL_ROWS)
        val inPlaceMoveWork = staged.move(64 + CLAUSE_PAGE_STAGED_INITIAL_ROWS, 64)
        assertTrue(forwardGrowWork > inPlaceMoveWork)
        assertEquals(ClausePages.PAGE_SIZE, staged.pageFor(64).lengths.size)
        assertContentEquals(intArrayOf(128, 129), staged[64])
    }

    @Test
    fun `prepared remap should size destination slabs once and leave pages untouched when deferred`() {
        val pages = ClausePages()
        repeat(192) { row -> pages.add(IntArray(8) { row * 8 + it }) }
        val retained = BooleanArray(192) { it in 64..127 || it in 128..131 || it in 160..191 }
        val originalPage0Slab = pages.pageFor(0).slab
        val originalPage1Slab = pages.pageFor(64).slab
        val tinyBudget = ReclamationPreparation(100L, 1024L, { false }, {})
        assertFailsWith<ReclamationPreparation.Deferred> { pages.prepareRetainedRemap(tinyBudget, retained) }
        assertTrue(pages.pageFor(0).slab === originalPage0Slab)
        assertTrue(pages.pageFor(64).slab === originalPage1Slab)
        assertEquals(192, pages.size)

        val budget = ReclamationPreparation(Long.MAX_VALUE, Long.MAX_VALUE, { false }, {})
        val planned = pages.prepareRetainedRemap(budget, retained)
        val remap = IntArray(192) { -1 }
        var survivors = 0
        for (i in retained.indices) if (retained[i]) remap[i] = survivors++
        for (i in remap.indices) if (remap[i] < 0) pages.release(i)

        var emptiedDstSlab: IntArray? = null
        var partialDstSlab: IntArray? = null
        for (i in remap.indices) {
            val target = remap[i]
            if (target < 0) continue
            val dstPage = target ushr ClausePages.PAGE_SHIFT
            pages.move(i, target, if (dstPage < planned.size) planned[dstPage] else 0)
            if (dstPage == 0 && emptiedDstSlab == null) emptiedDstSlab = pages.pageFor(0).slab
            if (dstPage == 1 && (i ushr ClausePages.PAGE_SHIFT) != dstPage && partialDstSlab == null) {
                partialDstSlab = pages.pageFor(64).slab
            }
        }
        pages.trimTo(survivors)

        assertTrue(pages.pageFor(0).slab === emptiedDstSlab)
        assertTrue(pages.pageFor(64).slab === partialDstSlab)
        assertEquals(survivors, pages.size)
        assertContentEquals(IntArray(8) { 64 * 8 + it }, pages[0])
        assertContentEquals(IntArray(8) { 128 * 8 + it }, pages[64])
        assertContentEquals(IntArray(8) { 191 * 8 + it }, pages[survivors - 1])
    }
}
