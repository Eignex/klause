package com.eignex.klause.propagation.factor.table

import com.eignex.klause.factor.PropagationReasonOracle
import com.eignex.klause.factor.PropagationReasonOracle.Outcome
import com.eignex.klause.factor.table.Table
import com.eignex.klause.intProblem
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.factorAt
import com.eignex.klause.propagation.recordingState
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class TablePropagatorExplanationTest {

    private fun wideShortTableProblem(): Problem {
        val arity = 8
        val numTuples = 64
        val lo = LongArray(numTuples * arity)
        val hi = LongArray(numTuples * arity)
        for (row in 0 until numTuples) {
            for (c in 0 until 6) {
                val bit = ((row ushr c) and 1).toLong()
                lo[row * arity + c] = bit
                hi[row * arity + c] = bit
            }
            // Column 6 is a wildcard on even rows and constrained to 1 on odd rows; column 7 is parity of bits 0..2.
            lo[row * arity + 6] = if ((row and 1) == 0) 0L else 1L
            hi[row * arity + 6] = 1L
            val parity = ((row and 1) xor ((row ushr 1) and 1) xor ((row ushr 2) and 1)).toLong()
            lo[row * arity + 7] = parity
            hi[row * arity + 7] = parity
        }
        return Problem(0, arity, Array(arity) { IntDomain(0, 1) }, listOf(Table(IntArray(arity) { it }, lo, hi)))
    }

    private fun wideSpanIntervalProblem(): Problem {
        val lo = longArrayOf(0, 0, 0, 0, 1, 70, 1, 0, 100, 1, 1, 120)
        val hi = longArrayOf(0, 0, 20, 0, 1, 90, 1, 0, 110, 1, 1, 140)
        return intProblem(
            Table(intArrayOf(0, 1, 2), lo, hi),
            IntDomain(0, 1),
            IntDomain(0, 1),
            IntDomain(0, 150),
        )
    }

    private fun aliasedTableProblem(short: Boolean): Problem {
        val lo = longArrayOf(0, 0, 0, 1, 1, 1, 1, 2, 0, 2, 2, 2)
        val hi = if (short) longArrayOf(0, 0, 0, 1, 1, 1, 1, 2, 1, 2, 2, 2) else null
        return intProblem(Table(intArrayOf(0, 0, 1), lo, hi), IntDomain(0, 2), IntDomain(0, 2))
    }

    @Test
    fun `wide short table prunes should be implied by their explanations`() {
        val outcome = PropagationReasonOracle.assertReasonsImply(
            wideShortTableProblem(),
            "wide-short-deduction",
        ) { state ->
            state.setInt(0, 1) && state.setInt(1, 0) && state.setInt(2, 1)
        }

        assertEquals(Outcome.DEDUCTION, outcome)
    }

    @Test
    fun `wide short table conflicts should be implied by their explanations`() {
        val outcome = PropagationReasonOracle.assertReasonsImply(
            wideShortTableProblem(),
            "wide-short-conflict",
        ) { state ->
            state.setInt(0, 1) && state.setInt(1, 0) && state.setInt(2, 1) && state.setInt(7, 1)
        }

        assertEquals(Outcome.CONFLICT, outcome)
    }

    @Test
    fun `wide span interval table prunes should stay sound beyond the bitmask width`() {
        val outcome = PropagationReasonOracle.assertReasonsImply(
            wideSpanIntervalProblem(),
            "wide-span-deduction",
        ) { state ->
            state.setInt(0, 0) && state.excludeIntValue(2, 10)
        }

        assertEquals(Outcome.DEDUCTION, outcome)
    }

    @Test
    fun `wide span interval table conflicts should stay sound beyond the bitmask width`() {
        val outcome = PropagationReasonOracle.assertReasonsImply(
            wideSpanIntervalProblem(),
            "wide-span-conflict",
        ) { state ->
            state.setInt(0, 1) && state.tightenIntMax(2, 95)
        }

        assertEquals(Outcome.CONFLICT, outcome)
    }

    @Test
    fun `aliased columns in ground and short tables should keep prune explanations sound`() {
        for (short in listOf(false, true)) {
            val outcome = PropagationReasonOracle.assertReasonsImply(
                aliasedTableProblem(short),
                "aliased-deduction-$short",
            ) { state ->
                state.tightenIntMin(0, 1) && state.excludeIntValue(0, 2)
            }

            assertEquals(Outcome.DEDUCTION, outcome)
        }
    }

    @Test
    fun `aliased columns in ground and short tables should keep conflict explanations sound`() {
        for (short in listOf(false, true)) {
            val outcome = PropagationReasonOracle.assertReasonsImply(
                aliasedTableProblem(short),
                "aliased-conflict-$short",
            ) { state ->
                state.setInt(0, 2) && state.tightenIntMax(1, 1)
            }

            assertEquals(Outcome.CONFLICT, outcome)
        }
    }

    @Test
    fun `conflict explanation should inspect a narrowed trailing column with the same work as column zero`() {
        val arity = 10
        val numTuples = 128
        fun conflictWorkForPinnedColumn(pinnedCol: Int): Long {
            val tuples = LongArray(numTuples * arity)
            for (row in 0 until numTuples) {
                for (c in 0 until arity) {
                    tuples[row * arity + c] = if (c == pinnedCol) 0L else ((row ushr (c % 7)) and 1).toLong()
                }
            }
            val problem = Problem(
                0,
                arity,
                Array(arity) { IntDomain(0, 1) },
                listOf(Table(IntArray(arity) { it }, tuples)),
            )
            val probe = recordingState(problem, level = 1)
            check(probe.setInt(pinnedCol, 1))
            val prop = probe.factorAt(0)
            assertFalse(prop.propagate(probe, 0))
            val before = probe.work
            val reason = assertNotNull(prop.conflictReason(probe, 0))
            assertEquals(1, reason.size)
            return probe.work - before
        }

        val firstColWork = conflictWorkForPinnedColumn(0)
        val lastColWork = conflictWorkForPinnedColumn(arity - 1)

        assertEquals(firstColWork, lastColWork)
    }

    @Test
    fun `conflict explanation with a standing tuple should still cite column domains`() {
        val problem = intProblem(
            Table(intArrayOf(0, 1), longArrayOf(0, 0, 1, 1)),
            IntDomain(0, 1),
            IntDomain(0, 1),
        )
        val state = recordingState(problem, level = 1)
        check(state.setInt(0, 0))

        val reason = assertNotNull(state.factorAt(0).conflictReason(state, 0))

        assertTrue(reason.isNotEmpty())
    }
}
