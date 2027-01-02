package com.eignex.klause.lp.engine

import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertTrue

class LpLayoutStorageTest {
    @Test
    fun `compaction should weigh live nonzeros instead of row counts`() {
        val one = ExactLpNumber.of(1L)
        val rows = LpScopedRows.initial(16).deactivate((1 until 16).toSet())
        val weights = (0..1).map { wideRow ->
            val model = exactModel(
                List(32) { exactColumn() },
                matrix = List(16) { column ->
                    if (column == 0) List(16) { ExactLpEntry(it, one) } else listOf(ExactLpEntry(wideRow, one))
                },
                rhs = LongArray(16),
            )
            rows.storageWeight(model.layoutStorage)
        }

        assertEquals(weights[0].retained + weights[0].retired, weights[1].retained + weights[1].retired)
        assertFalse(weights[0].warrantsCompaction())
        assertTrue(weights[1].warrantsCompaction())
    }
}
