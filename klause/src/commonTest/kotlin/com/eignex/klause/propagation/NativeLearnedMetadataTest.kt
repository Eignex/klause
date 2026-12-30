package com.eignex.klause.propagation

import com.eignex.klause.solver.search.LearnedRowColumn
import com.eignex.klause.solver.search.LearnedRowStage
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse

class NativeLearnedMetadataTest {
    @Test
    fun `metadata pages past the initial page table should remain readable`() {
        val metadata = NativeLearnedMetadata()
        repeat(33_000) { metadata.add(it, false, -1, it.toLong() + 1L) }

        val values = listOf(16, 2064, 32_784, 32_999).map { metadata[it, LearnedRowColumn.LBD] }

        assertEquals(listOf(16, 2064, 32_784, 32_999), values)
        assertEquals(17L, metadata.admission(16))
    }

    @Test
    fun `releasing an empty page should preserve other learned rows`() {
        val metadata = NativeLearnedMetadata()
        repeat(32) { metadata.add(it + 1, it == 16, it, it.toLong() + 1L) }

        repeat(16) { metadata.release(it) }

        assertEquals(32, metadata.size)
        assertEquals(LearnedRowStage.RETIRED, metadata[0, LearnedRowColumn.STAGES])
        assertEquals(17, metadata[16, LearnedRowColumn.LBD])
        assertEquals(1, metadata[16, LearnedRowColumn.PERMANENT])
        assertEquals(17L, metadata.admission(16))
    }

    @Test
    fun `moving into a released page should preserve every policy value`() {
        val metadata = NativeLearnedMetadata()
        repeat(32) { metadata.add(it + 1, it == 16, it, it.toLong() + 1L) }
        for (column in 0..8) metadata[16, column] = column + 10
        repeat(16) { metadata.release(it) }

        metadata.move(16, 0)
        metadata.truncateTo(1)

        for (column in 0..8) assertEquals(column + 10, metadata[0, column])
        assertEquals(17L, metadata.admission(0))
        assertEquals(1, metadata.size)
    }

    @Test
    fun `appending after truncation should clear the former row state`() {
        val metadata = NativeLearnedMetadata()
        repeat(4) { metadata.add(9, false, it, it.toLong()) }
        metadata[1, LearnedRowColumn.STAGES] = 15
        metadata[1, LearnedRowColumn.BOOL_REASONS] = 2
        metadata[1, NativeLearnedMetadata.WATCH_SECOND] = 8
        metadata.truncateTo(1)

        metadata.add(2, true, 20, 42L)

        assertEquals(0, metadata[1, LearnedRowColumn.STAGES])
        assertEquals(0, metadata[1, LearnedRowColumn.BOOL_REASONS])
        assertEquals(0, metadata[1, NativeLearnedMetadata.WATCH_SECOND])
        assertEquals(2, metadata[1, LearnedRowColumn.LBD])
        assertEquals(42L, metadata.admission(1))
    }

    @Test
    fun `an unused startup reservation should release before any row is admitted`() {
        val metadata = NativeLearnedMetadata()

        metadata.releaseEmptyReservation()

        assertFalse(metadata.hasEmptyReservation)
        assertEquals(0, metadata.size)
        metadata.add(2, true, 4, 9L)
        assertEquals(2, metadata[0, LearnedRowColumn.LBD])
        assertEquals(9L, metadata.admission(0))
    }
}
