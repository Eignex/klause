package com.eignex.klause.solver.search

import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertTrue

class LearnedPolicyRowsTest {
    @Test
    fun `queued metadata release should finish beside a surviving first page`() {
        val rows = LearnedPolicyRows(6, true)
        val clause = Any()
        repeat(16) { rows.add(16, 2, true, -1, it.toLong(), clause) }
        repeat(20_000) { rows.add(16, 9, false, 7, it.toLong() + 16L, clause) }
        for (index in 16 until rows.size) rows.enqueueRetired(index)

        repeat(128) {
            val budget = ReclamationPreparation(32_768L, 4096L, { false }, {})
            try {
                while (rows.hasRetiredRows) {
                    budget.visit(32L, 16L)
                    budget.visit(0L)
                    rows.releaseRetired()
                }
            } catch (_: ReclamationPreparation.Deferred) { }
            assertTrue(budget.work <= 32_768L)
        }

        assertFalse(rows.hasRetiredRows)
        assertEquals(20_016, rows.size)
        assertEquals(15L, rows.admission(15))
        assertEquals(8, rows[16, LearnedRowColumn.STAGES])
    }

    @Test
    fun `releasing every page past the initial page table should keep the rows before it`() {
        val rows = LearnedPolicyRows(9, false)
        repeat(32_768) { rows.add(0, 9, false, -1, it.toLong(), null) }
        repeat(40_000) { rows.add(0, 9, false, -1, it.toLong(), null) }

        for (index in 32_768 until 72_768) rows.release(index)

        assertEquals(9, rows[32_767, LearnedRowColumn.LBD])
        assertEquals(0L, rows.admission(72_767))
    }

    @Test
    fun `an emptied metadata page should take a remapped live row`() {
        val rows = LearnedPolicyRows(9, false)
        repeat(48) { rows.add(0, it, false, -1, it.toLong() + 1L, null) }
        for (index in 16..31) rows.release(index)
        rows.move(32, 16)

        assertEquals(32, rows[16, LearnedRowColumn.LBD])
        assertEquals(33L, rows.admission(16))
    }

    @Test
    fun `a renewed row should start without its former marks`() {
        val rows = LearnedPolicyRows(9, false)
        repeat(2) { rows.add(0, 9, false, -1, it.toLong(), null) }
        rows.addStage(1, LearnedRowStage.RETIRED)
        rows[1, 8] = 5

        rows.renew(1, 3, true, 7L)

        assertFalse(rows.hasStage(1, LearnedRowStage.RETIRED))
        assertEquals(0, rows[1, 8])
        assertEquals(3, rows[1, LearnedRowColumn.LBD])
        assertEquals(1, rows[1, LearnedRowColumn.PERMANENT])
        assertEquals(7L, rows.admission(1))
        assertEquals(9, rows[0, LearnedRowColumn.LBD])
    }
}
