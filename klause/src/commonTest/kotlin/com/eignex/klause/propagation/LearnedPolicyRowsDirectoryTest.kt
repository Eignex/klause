package com.eignex.klause.propagation

import com.eignex.klause.solver.search.ReclamationPreparation
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertTrue

class LearnedPolicyRowsDirectoryTest {
    @Test
    fun `unlinking the last page in a chunk should fund directory upkeep before mutation`() {
        val rows = LearnedPolicyRows(6, true)
        rows.add(0, 9, false, -1, 1L, null)
        val chunk = 128 * 16
        rows.move(0, chunk)
        rows.move(0, chunk + 16)
        rows.move(0, 513 * chunk)
        rows.release(chunk)
        val ordinary = ReclamationPreparation(Long.MAX_VALUE, 0L, { false }, {})
        rows.sweepDirectory(ordinary)
        rows.release(chunk + 16)

        assertFailsWith<ReclamationPreparation.Deferred> {
            rows.sweepDirectory(ReclamationPreparation(ordinary.work, 0L, { false }, {}))
        }

        rows.sweepDirectory(ReclamationPreparation(Long.MAX_VALUE, 0L, { false }, {}))
        assertTrue(sweepFinished(rows::sweepDirectory))
        assertEquals(1L, rows.admission(513 * chunk))
    }

    @Test
    fun `a sparse directory should retain each live chunk through shrinking and refilling`() {
        val rows = LearnedPolicyRows(6, true)
        rows.add(0, 9, false, -1, 1L, null)
        val chunk = 128 * 16
        for (index in 1..513) rows.move(0, index * chunk)
        for (index in 1..512) rows.release(index * chunk)
        rows.sweepDirectory(ReclamationPreparation(Long.MAX_VALUE, 0L, { false }, {}))
        assertEquals(1L, rows.admission(513 * chunk))

        rows.move(0, 17 * chunk)
        rows.release(513 * chunk)
        rows.sweepDirectory(ReclamationPreparation(Long.MAX_VALUE, 0L, { false }, {}))

        assertEquals(1L, rows.admission(17 * chunk))
        assertEquals(0L, rows.admission(513 * chunk))
    }
}
