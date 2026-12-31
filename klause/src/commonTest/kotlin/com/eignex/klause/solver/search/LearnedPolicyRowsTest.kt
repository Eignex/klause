package com.eignex.klause.solver.search

import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertNull
import kotlin.test.assertSame
import kotlin.test.assertTrue

class LearnedPolicyRowsTest {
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

    @Test
    fun `an emptied full page past the first should take a remapped live row`() {
        val rows = LearnedPolicyRows(9, false)
        repeat(192) { rows.add(0, it, false, -1, it.toLong() + 1L, null) }
        for (index in 64..127) rows.release(index)
        rows.move(128, 64)

        assertEquals(128, rows[64, LearnedRowColumn.LBD])
        assertEquals(129L, rows.admission(64))
        assertEquals(LearnedRowStage.RETIRED, rows[65, LearnedRowColumn.STAGES])
    }

    @Test
    fun `packed admission keys should round-trip full 64-bit values without touching adjacent columns`() {
        val rows = LearnedPolicyRows(9, objectColumns = false, reserve = false)
        val values = listOf(0L, 1L, -1L, 0x0000_0001_8000_0000L, Long.MIN_VALUE, Long.MAX_VALUE)
        for ((index, key) in values.withIndex()) {
            rows.add(0, index + 2, index % 2 == 0, index, key, null)
            rows[index, 8] = index + 100
        }

        for ((index, key) in values.withIndex()) {
            assertEquals(key, rows.admission(index))
            assertEquals(index + 100, rows[index, 8])
        }
    }

    @Test
    fun `moving a row should preserve its 64-bit admission key and adjacent columns`() {
        val rows = LearnedPolicyRows(9, objectColumns = false, reserve = false)
        repeat(4) { rows.add(0, it + 2, false, it, it.toLong(), null) }
        rows.setAdmission(3, 0x0000_0001_8000_0000L)
        rows[3, 8] = 103

        rows.move(3, 1)

        assertEquals(0x0000_0001_8000_0000L, rows.admission(1))
        assertEquals(103, rows[1, 8])
    }

    @Test
    fun `renewing a row should replace its 64-bit admission key while clearing extra columns`() {
        val rows = LearnedPolicyRows(9, objectColumns = false, reserve = false)
        rows.add(0, 2, false, 0, 1L, null)
        rows[0, 8] = 100

        rows.renew(0, 5, true, Long.MIN_VALUE)

        assertEquals(Long.MIN_VALUE, rows.admission(0))
        assertEquals(0, rows[0, 8])
    }

    @Test
    fun `updating an admission key should preserve adjacent columns`() {
        val rows = LearnedPolicyRows(9, objectColumns = false, reserve = false)
        rows.add(0, 4, false, 2, -1L, null)
        rows[0, 8] = 102

        rows.setAdmission(0, Long.MAX_VALUE)

        assertEquals(Long.MAX_VALUE, rows.admission(0))
        assertEquals(102, rows[0, 8])
    }

    @Test
    fun `truncating a partial page past the first should clear abandoned slots and regrow once`() {
        val rows = LearnedPolicyRows(9, objectColumns = false, reserve = false)
        repeat(70) { rows.add(0, it, false, -1, it.toLong(), null) }
        rows[65, LearnedRowColumn.STAGES] = LearnedRowStage.USED
        rows[65, 8] = 99

        rows.truncateTo(65)
        assertTrue(rows.growthWork > 0L)
        rows.add(0, 4, true, 12, 500L, null)

        assertEquals(0, rows[65, LearnedRowColumn.STAGES])
        assertEquals(0, rows[65, 8])
        assertEquals(4, rows[65, LearnedRowColumn.LBD])
        assertEquals(500L, rows.admission(65))
        assertEquals(0L, rows.growthWork)
    }

    @Test
    fun `releasing bit 63 of full object-column pages should clear propagators and payloads`() {
        val rows = LearnedPolicyRows(6, objectColumns = true, reserve = false)
        val propagators = Array(130) { Any() }
        val payloads = Array(130) { Any() }
        for (index in 0 until 130) {
            rows.add(LearnedRowStage.PURE_BOOL, index, false, -1, index.toLong(), propagators[index])
            rows.setPayload(index, payloads[index])
        }

        rows.enqueueRetired(63)
        rows.enqueueRetired(127)
        rows.releaseRetired()
        rows.releaseRetired()

        assertFalse(rows.hasRetiredRows)
        assertSame(propagators[62], rows.propagator(62))
        assertSame(payloads[62], rows.payload(62))
        assertNull(rows.propagator(63))
        assertNull(rows.payload(63))
        assertNull(rows.propagator(127))
        assertNull(rows.payload(127))
    }

    @Test
    fun `truncating to bit 63 of a page should keep lower object columns and retire slot 63`() {
        val rows = LearnedPolicyRows(6, objectColumns = true, reserve = false)
        val propagators = Array(130) { Any() }
        val payloads = Array(130) { Any() }
        for (index in 0 until 130) {
            rows.add(LearnedRowStage.PURE_BOOL, index, false, -1, index.toLong(), propagators[index])
            rows.setPayload(index, payloads[index])
        }

        rows.truncateTo(63)

        assertEquals(63, rows.size)
        assertSame(propagators[62], rows.propagator(62))
        assertSame(payloads[62], rows.payload(62))
        assertEquals(LearnedRowStage.RETIRED, rows[63, LearnedRowColumn.STAGES])
    }

    @Test
    fun `learned clause queue should compact retired entries and remap surviving handles`() {
        val queue = LearnedClauseQueue()
        for (fid in intArrayOf(10, 11, 12, 13, 14)) queue.add(fid)
        queue.head = 1

        queue.compactRetired { it == 12 }
        assertEquals(3, queue.pendingCount)
        assertContentEquals(intArrayOf(11, 13, 14), queue.ids.toIntArray())

        val remap = intArrayOf(-1, 0, -1, 1, 2)
        queue.remap(remap, baseOffset = 10) { it != 1 }
        assertContentEquals(intArrayOf(10, 12), queue.ids.toIntArray())
    }

    @Test
    fun `learned clause queue budgeted sweep should resume after deferral and skip retired entries`() {
        val queue = LearnedClauseQueue()
        repeat(10) { queue.add(it) }
        queue.head = 2

        val partial = ReclamationPreparation(3L, 1024L, { false }, {})
        try {
            queue.sweep(partial) { it % 2 == 0 }
        } catch (_: ReclamationPreparation.Deferred) {
        }
        val full = ReclamationPreparation(100L, 1024L, { false }, {})
        queue.sweep(full) { it % 2 == 0 }

        assertContentEquals(intArrayOf(0, 1, 2, 4, 6, 8), queue.ids.toIntArray())
    }

    @Test
    fun `learned recheck queue should enqueue mismatched level rows on undo and release on retire`() {
        val rows = LearnedPolicyRows(6, objectColumns = false, reserve = false)
        repeat(3) { rows.add(0, 2, false, -1, it.toLong(), null) }
        val rechecks = LearnedRecheckQueue()

        rechecks.markMismatchedLevelPin(rows, 0)
        rechecks.markMismatchedLevelPin(rows, 1)
        assertEquals(2, rechecks.mismatchedLevelPins)

        rechecks.onRetire(rows, 0)
        assertEquals(1, rechecks.mismatchedLevelPins)
        assertFalse(rows.hasStage(0, LearnedRowStage.MISMATCHED_LEVEL_PIN))

        assertTrue(rechecks.onUndo(rows, 1, item = 101))
        assertEquals(0, rechecks.mismatchedLevelPins)
        assertFalse(rechecks.enqueue(rows, 1, item = 101))
        assertContentEquals(intArrayOf(101), rechecks.ids.toIntArray())

        rechecks.clearQueued(rows, 1)
        assertFalse(rows.hasStage(1, LearnedRowStage.RECHECK_QUEUED))
    }
}
