package com.eignex.klause.factor.table.internals

import com.eignex.klause.ir.IntDomain
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class TableGroupCacheTest {
    @Test
    fun `a sweep finishing during another check should retain its complete bounds`() {
        val cache = TableGroupCache(2, longArrayOf(0, 0, 1, 1), null)
        val zeros = longArrayOf(0, 0)
        val ones = longArrayOf(1, 1)

        cache.recordIfUnchanged(zeros, zeros) { col ->
            if (col == 1) cache.recordIfUnchanged(ones, ones) { IntDomain(1, 1) }
            IntDomain(0, 0)
        }

        assertTrue(cache.matchesNoop { IntDomain(1, 1) })
        assertFalse(cache.matchesNoop { IntDomain(0, 1) })
        assertFalse(cache.matchesNoop { IntDomain(1, 2) })
    }

    @Test
    fun `interrupted support construction should publish no partial shared index`() {
        val cache = TableGroupCache(2, LongArray(256) { (it / 2).toLong() }, null)
        var visits = 0
        assertFailsWith<IllegalStateException> {
            cache.supports { if (++visits == 4) error("stopped construction") }
        }

        val index = assertNotNull(cache.supports {})
        val rows = ArrayList<Int>()
        index.columns[1].forEachRow(64, 64, rows::add)

        assertEquals(listOf(64), rows)
    }
}
