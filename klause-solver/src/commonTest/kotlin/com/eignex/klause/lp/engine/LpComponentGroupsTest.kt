package com.eignex.klause.lp.engine

import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.IntArrayList
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class LpComponentGroupsTest {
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
