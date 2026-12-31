package com.eignex.klause.projection

import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertTrue

class ProjectionTableTest {
    @Test
    fun `a selection with many distinct descriptors should preserve every entry`() {
        val selected = (0..256).map { if (it == 0) null else it.toString() } + listOf(null, "255")

        val table = ProjectionTable.capture(selected.size, compact = true, selected::get)

        assertEquals(selected, table.indices.map(table::get))
    }

    @Test
    fun `keepingPrefix preserves a uniform prefix when appending differing tail descriptors`() {
        val base = ProjectionTable.uniform(300, compact = true, "clause")

        val appended = base.keepingPrefix(300, 302) { index -> if (index == 300) "bound" else "clause" }

        assertEquals(302, appended.size)
        assertEquals(300, appended.uniformSpan)
        assertFalse(appended.isUniform)
        assertEquals("clause", appended[0])
        assertEquals("clause", appended[299])
        assertEquals("bound", appended[300])
        assertEquals("clause", appended[301])
    }

    @Test
    fun `keepingPrefix evaluates all across both prefix and appended tail descriptors`() {
        val base = ProjectionTable.uniform(300, compact = true, "clause")
        val appended = base.keepingPrefix(300, 302) { index -> if (index == 300) "bound" else "clause" }

        assertTrue(appended.all { it == "clause" || it == "bound" })
        assertFalse(appended.all { it == "clause" })
    }

    @Test
    fun `keepingPrefix collapses back to uniform when tail descriptors match the prefix`() {
        val base = ProjectionTable.uniform(300, compact = true, "clause")
        val appended = base.keepingPrefix(300, 301) { "bound" }

        val replaced = appended.keepingPrefix(300, 301) { "clause" }

        assertTrue(replaced.isUniform)
        assertEquals(301, replaced.uniformSpan)
        assertEquals("clause", replaced[300])
    }
}
