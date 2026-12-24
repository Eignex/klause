package com.eignex.klause.propagation

import com.eignex.klause.factor.bool.ClausePropagator
import com.eignex.util.arrays.emptyIntArray
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertTrue

class LearnedPolicyRowsTest {
    @Test
    fun `queued metadata release should finish beside a surviving first page`() {
        val rows = LearnedPolicyRows(6, 8, true)
        val clause = ClausePropagator(intArrayOf(0, 1), emptyIntArray(), intArrayOf(0, 2))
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
                rows.sweepDirectory(budget)
            } catch (_: ReclamationPreparation.Deferred) { }
            assertTrue(budget.work <= 32_768L)
        }

        val idle = ReclamationPreparation(24L, 256L, { false }, {})
        rows.sweepDirectory(idle)
        assertEquals(0L, idle.work)
        assertFalse(rows.hasRetiredRows)
        assertEquals(20_016, rows.size)
        assertEquals(15L, rows.admission(15))
        assertEquals(8, rows[16, GeneralLearnedRows.STAGES])
    }

    @Test
    fun `cancellation after header funding should retain a released metadata page`() {
        val rows = NativeLearnedMetadata()
        repeat(32) { rows.add(9, false, -1, it.toLong()) }
        for (index in 16..31) rows.release(index)
        var work = 0L
        val budget = ReclamationPreparation(24L, 256L, { work >= 24L }, { work += it })

        assertFailsWith<ReclamationPreparation.Deferred> { rows.sweepDirectory(budget) }

        assertEquals(24L, work)
        val retry = ReclamationPreparation(24L, 256L, { false }, {})
        rows.sweepDirectory(retry)
        assertEquals(24L, retry.work)
    }

    @Test
    fun `releasing every page past the initial page table should keep the rows before it`() {
        val rows = NativeLearnedMetadata()
        repeat(32_768) { rows.add(9, false, -1, it.toLong()) }
        repeat(40_000) { rows.add(9, false, -1, it.toLong()) }

        for (index in 32_768 until 72_768) rows.release(index)
        rows.sweepDirectory(ReclamationPreparation(1_000_000L, 256L, { false }, {}))

        val idle = ReclamationPreparation(24L, 256L, { false }, {})
        rows.sweepDirectory(idle)
        assertEquals(0L, idle.work)
        assertEquals(9, rows[32_767, NativeLearnedMetadata.LBD])
    }

    @Test
    fun `a queued metadata page should retain a remapped live row`() {
        val rows = NativeLearnedMetadata()
        repeat(48) { rows.add(it, false, -1, it.toLong() + 1L) }
        for (index in 16..31) rows.release(index)
        rows.move(32, 16)

        rows.sweepDirectory(ReclamationPreparation(24L, 256L, { false }, {}))

        assertEquals(32, rows[16, NativeLearnedMetadata.LBD])
        assertEquals(33L, rows.admission(16))
    }
}
