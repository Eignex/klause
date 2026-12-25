package com.eignex.klause.projection

import kotlin.test.Test
import kotlin.test.assertEquals

class ProjectionTableTest {
    @Test
    fun `a selection with many distinct descriptors should preserve every entry`() {
        val selected = (0..256).map { if (it == 0) null else it.toString() } + listOf(null, "255")

        val table = ProjectionTable.capture(selected.size, compact = true, selected::get)

        assertEquals(selected, table.indices.map(table::get))
    }
}
