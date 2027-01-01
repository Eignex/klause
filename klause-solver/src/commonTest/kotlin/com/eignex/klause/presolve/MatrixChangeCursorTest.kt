package com.eignex.klause.presolve

import com.eignex.klause.boolProblem
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.IntBounds
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.util.Cancellation
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class MatrixChangeCursorTest {
    @Test
    fun `short grants resume duplicate changes in first occurrence order and publish each batch once`() {
        val problem = Problem.of(
            numBoolVars = 2,
            intBounds = IntBounds.fromModelBounds(longArrayOf(0, 0), longArrayOf(10, 10), null, null),
            factors = emptyArray(),
            numRealVars = 2,
            realLower = doubleArrayOf(0.0, 0.0),
            realUpper = doubleArrayOf(10.0, 10.0),
        )
        val matrix = PresolveMatrix(problem, MatrixColumns.fromProblem(problem))
        repeat(2) { matrix.addFactor(Clause(intArrayOf(Lit.make(it, true)))) }
        val log = matrix.changeLog
        val streams = listOf<(MatrixChangeCursor, ExecutionControl) -> IntArray?>(
            matrix::drainChangedSlotIds,
            matrix::drainChangedSlots,
            matrix::drainChangedBoolCols,
            matrix::drainChangedIntCols,
            matrix::drainChangedRealCols,
        )
        for (drain in streams) {
            val cursor = matrix.syncedCursor()
            repeat(17) {
                log.recordSlot(1)
                log.recordBoolCol(1)
                log.recordIntCol(1)
                log.recordRealCol(1)
            }
            val budget = PresolveBudget(100)
            assertNull(drain(cursor, budget.slice(3)))
            assertTrue(budget.spent() > 0 && budget.spent() <= 3)
            for (id in 0..1) {
                log.recordSlot(id)
                log.recordBoolCol(id)
                log.recordIntCol(id)
                log.recordRealCol(id)
            }

            val batch = (1..32).firstNotNullOfOrNull { drain(cursor, budget.slice(1)) }
            assertContentEquals(intArrayOf(1, 0), assertNotNull(batch))
            assertContentEquals(intArrayOf(), drain(cursor, ExecutionControl.Never))
        }
    }

    @Test
    fun `interrupted first visit excludes slots removed before publication`() {
        val problem = boolProblem(2)
        val matrix = PresolveMatrix(problem, MatrixColumns.fromProblem(problem))
        repeat(2) { matrix.addFactor(Clause(intArrayOf(Lit.make(it, true)))) }
        val cursor = matrix.newCursor()

        assertNull(matrix.drainChangedSlots(cursor, PresolveBudget(1).slice(1)))
        assertFalse(cursor.hasVisitedSlots)
        matrix.tombstone(0)

        assertContentEquals(intArrayOf(1), matrix.drainChangedSlots(cursor, ExecutionControl.Never))
        assertTrue(cursor.hasVisitedSlots)
    }

    @Test
    fun `a cancelled duplicate scan leaves tombstone notifications pending`() {
        val problem = boolProblem(1)
        val matrix = PresolveMatrix(problem, MatrixColumns.fromProblem(problem))
        val slot = matrix.addFactor(Clause(intArrayOf(Lit.make(0, true))))
        val cursor = matrix.syncedCursor()
        repeat(1024) { matrix.changeLog.recordSlot(slot) }
        matrix.tombstone(slot)
        val budget = PresolveBudget(Long.MAX_VALUE)
        val control = budget.orSpent(ExecutionControl(Cancellation { budget.spent() > 0 }))

        assertNull(matrix.drainChangedSlotIds(cursor, control))
        assertTrue(budget.spent() in 1L until 1024L)
        assertTrue(matrix.changeLog.hasPendingSlots(cursor))
        assertContentEquals(intArrayOf(slot), matrix.drainChangedSlotIds(cursor, ExecutionControl.Never))
    }

    @Test
    fun `a resumed first visit omits temporary Boolean columns after rollback`() {
        val problem = boolProblem(1)
        val matrix = PresolveMatrix(problem, MatrixColumns.fromProblem(problem))
        val cursor = matrix.newCursor()
        matrix.beginTransaction()
        matrix.appendBoolColumns(2)
        assertNull(matrix.drainChangedBoolCols(cursor, PresolveBudget(2).slice(2)))

        matrix.rollbackTransaction()

        assertContentEquals(intArrayOf(0), matrix.drainChangedBoolCols(cursor))
    }

    @Test
    fun `rolled back changes do not survive an interrupted drain when log offsets are reused`() {
        val problem = boolProblem(2)
        val matrix = PresolveMatrix(problem, MatrixColumns.fromProblem(problem))
        val cursor = matrix.syncedCursor()
        matrix.beginTransaction()
        repeat(4) { matrix.changeLog.recordBoolCol(0) }
        assertNull(matrix.drainChangedBoolCols(cursor, PresolveBudget(2).slice(2)))
        matrix.rollbackTransaction()
        repeat(4) { matrix.changeLog.recordBoolCol(1) }

        assertContentEquals(intArrayOf(1), matrix.drainChangedBoolCols(cursor, ExecutionControl.Never))
    }
}
