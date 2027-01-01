package com.eignex.klause.presolve

import com.eignex.klause.ir.Problem
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class MatrixReadBatchTest {
    @Test
    fun `an interrupted proposal leaves its candidate pending after a completed miss`() {
        val problem = Problem(3, 0, emptyArray(), listOf(clause(pos(0)), clause(pos(1)), clause(pos(2))))
        val matrix = assertNotNull(PresolveMatrixCodec.load(problem, foldSingleVar = false))
        val batch = MatrixReadBatch(matrix)
        var stopped = false

        val next = batch.scan<Unit>(
            0, 3, slotAt = { it },
            canStart = { true },
            stopped = { stopped },
            analyze = { slot ->
                stopped = slot == 2
                if (slot == 1) null else Unit
            },
            commit = { slot, _ -> matrix.tombstone(slot) },
        )

        assertEquals(2, next)
        assertEquals(2, matrix.liveSlotCount)
        assertTrue(matrix.isLive(1))
        assertTrue(matrix.isLive(next))
    }

    @Test
    fun `an edit during analysis prevents publication of a stale proposal`() {
        val problem = Problem(2, 0, emptyArray(), listOf(clause(pos(0)), clause(pos(1))))
        val matrix = assertNotNull(PresolveMatrixCodec.load(problem, foldSingleVar = false))

        assertFailsWith<IllegalStateException> {
            MatrixReadBatch(matrix).scan<Unit>(
                0, 1, slotAt = { it },
                canStart = { true },
                stopped = { false },
                analyze = { matrix.tombstone(1) },
                commit = { slot, _ -> matrix.tombstone(slot) },
            )
        }

        assertTrue(matrix.isLive(0))
    }
}
