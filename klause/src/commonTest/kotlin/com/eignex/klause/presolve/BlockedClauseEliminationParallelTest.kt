package com.eignex.klause.presolve

import com.eignex.klause.ir.Problem
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class BlockedClauseEliminationParallelTest {
    @Test
    fun `an early non-tautological resolvent still charges the complete live posting scan`() {
        val clauses = List(2 * BCE_CLAUSES_PER_LANE) { i ->
            if (i % 2 == 0) clause(pos(0), pos(1)) else clause(neg(0), pos(2))
        }
        val problem = Problem(3, 0, emptyArray(), clauses)
        fun cost(team: PresolveParallelism?): Long {
            val matrix = assertNotNull(PresolveMatrixCodec.load(problem, foldSingleVar = false))
            val budget = PresolveBudget(Long.MAX_VALUE).also { it.parallelism = team }
            val result = BlockedClauseElimination.eliminateOnMatrix(
                matrix, matrix.newCursor(), setOf(1, 2), budget.slice(budget.allowance),
            )
            assertFalse(result.interrupted)
            assertFalse(result.changed)
            return budget.spent()
        }

        val team = PresolveParallelism(2)
        assertEquals(cost(null), cost(team))
        assertTrue(team.batches > 0)
    }

    @Test
    fun `deleting an opposite in another lane should unblock a clause and preserve reverse repairs`() {
        val width = BCE_CLAUSES_PER_LANE
        val clauses = buildList {
            add(clause(pos(0), pos(1)))
            add(clause(pos(3), pos(4)))
            repeat(width - 2) { add(clause(pos(5 + 2 * it), pos(6 + 2 * it))) }
            add(clause(neg(0), pos(2)))
            add(clause(neg(3), pos(4)))
            repeat(width - 2) { add(clause(neg(5 + 2 * it), neg(6 + 2 * it))) }
        }
        val problem = Problem(5 + 2 * width, 0, emptyArray(), clauses)
        val matrix = assertNotNull(PresolveMatrixCodec.load(problem, foldSingleVar = false))
        val team = PresolveParallelism(2)
        val budget = PresolveBudget(Long.MAX_VALUE).also { it.parallelism = team }

        val result = BlockedClauseElimination.eliminateOnMatrix(
            matrix, matrix.newCursor(), setOf(2, 4), budget.slice(budget.allowance),
        )

        assertTrue(team.batches > 0)
        assertFalse(result.interrupted)
        assertFalse(matrix.isLive(width))
        assertTrue(matrix.isLive(1))
        assertTrue(matrix.isLive(width + 1))
        assertEquals(2, matrix.liveSlotCount)
        // The second repair makes x0 false, so x1 must be repaired afterwards.
        val witness = BooleanArray(problem.numBoolVars) { it == 0 || it == 4 }
        matrix.composedRebuilds().rebuildInto(witness)
        assertTrue(clausesHold(problem.factors, witness))
        assertFalse(witness[2])
    }

    @Test
    fun `exhausting a slice during a batch should preserve earlier repairs and resume the unfinished suffix`() {
        val clauses = List(4 * BCE_CLAUSES_PER_LANE) { clause(pos(2 * it), pos(2 * it + 1)) }
        val problem = Problem(2 * clauses.size, 0, emptyArray(), clauses)
        fun load() = assertNotNull(PresolveMatrixCodec.load(problem, foldSingleVar = false))
        val serial = load()
        val full = PresolveBudget(Long.MAX_VALUE)
        BlockedClauseElimination.eliminateOnMatrix(serial, serial.newCursor(), control = full.slice(full.allowance))

        val matrix = load()
        val cursor = matrix.newCursor()
        val resume = ClauseSweepResume()
        val team = PresolveParallelism(2)
        val budget = PresolveBudget(Long.MAX_VALUE).also { it.parallelism = team }
        val first = BlockedClauseElimination.eliminateOnMatrix(
            matrix, cursor, control = budget.slice(full.spent() * 3 / 4), resume = resume,
        )

        assertTrue(team.batches > 0)
        assertTrue(first.interrupted)
        assertTrue(first.changed)
        assertTrue(matrix.isLive(clauses.lastIndex))
        val partial = BooleanArray(problem.numBoolVars)
        matrix.composedRebuilds().rebuildInto(partial)
        for (i in clauses.indices) assertEquals(!matrix.isLive(i), partial[2 * i] || partial[2 * i + 1])

        val second = BlockedClauseElimination.eliminateOnMatrix(
            matrix, cursor, control = budget.slice(budget.remaining()), resume = resume,
        )
        assertFalse(second.interrupted)
        assertEquals(0, matrix.liveSlotCount)
        val witness = BooleanArray(problem.numBoolVars)
        matrix.composedRebuilds().rebuildInto(witness)
        assertTrue(clausesHold(problem.factors, witness))
    }
}
