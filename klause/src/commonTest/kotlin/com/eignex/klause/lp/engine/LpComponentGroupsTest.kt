package com.eignex.klause.lp.engine

import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.IntArrayList
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class LpComponentGroupsTest {
    @Test
    fun `cancelled grouping should leave the original coordinates usable`() {
        for (stopAt in listOf(1, 17, 25)) {
            val model = separateCovers(8, cost = 0L)
            val groups = singletonGroups(8)
            val rows = model.rowIndex()
            var polls = 0

            val cancelled = groups.coarsen(model, rows, 13L, ExecutionControl { ++polls >= stopAt },
                LpProjectionMeter())
            val retried = assertNotNull(groups.coarsen(model, rows, 13L, ExecutionControl.Never,
                LpProjectionMeter()))

            assertNull(cancelled)
            assertEquals((0 until 8).toList(), groups.columns.flattened())
            assertEquals((0 until 8).toList(), retried.columns.flattened())
            assertEquals((0 until 8).toList(), retried.rows.flattened())
            assertEquals(2, retried.blocks)
        }
    }

    @Test
    fun `grouping should withhold a plan that exceeds its preparation allowance`() {
        val model = separateCovers(8, cost = 0L)
        val groups = singletonGroups(8)
        val rows = model.rowIndex()
        val measured = LpProjectionMeter()
        assertNotNull(groups.coarsen(model, rows, 13L, ExecutionControl.Never, measured))
        val bounded = LpProjectionMeter(workLimit = measured.work - 1L)

        assertFailsWith<LpProjectionStop> {
            groups.coarsen(model, rows, 13L, ExecutionControl.Never, bounded)
        }

        assertTrue(bounded.work > 0L)
        assertTrue(measured.allocation > 0L)
        assertEquals((0 until 8).toList(), groups.columns.flattened())
    }

    @Test
    fun `a merge should require a lower modeled cost than separate owners`() {
        val model = separateCovers(4, cost = 0L)
        val groups = singletonGroups(4)
        val rows = model.rowIndex()

        val equalCost = assertNotNull(groups.coarsen(model, rows, 12L, ExecutionControl.Never, LpProjectionMeter()))
        val lowerCost = assertNotNull(groups.coarsen(model, rows, 13L, ExecutionControl.Never, LpProjectionMeter()))

        assertEquals(2, equalCost.blocks)
        assertEquals(1, lowerCost.blocks)
    }

    @Test
    fun `packing excess blocks should bound component count while preserving coordinates`() {
        val model = separateCovers(20, cost = 0L)
        val groups = singletonGroups(20)
        val rows = model.rowIndex()

        val packed = assertNotNull(groups.packExcessBlocks(model, rows, maxBlocks = 4, ExecutionControl.Never, null))

        assertTrue(packed.blocks <= 4)
        assertEquals((0 until 20).toList(), packed.columns.flattened().sorted())
        assertEquals((0 until 20).toList(), packed.rows.flattened().sorted())
    }

    private fun singletonGroups(count: Int) = LpComponentGroups(Array(count) { IntArrayList().apply { add(it) } },
        Array(count) { IntArrayList().apply { add(it) } }, count)

    private fun Array<IntArrayList>.flattened(): List<Int> = flatMap { it.toIntArray().toList() }
}
