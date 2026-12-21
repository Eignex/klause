package com.eignex.klause.propagation

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.LinearPropagator
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertTrue

class LearnedRowActivityTest {
    @Test
    fun `a learned row should tighten like the full scan once its slack falls below a term width`() {
        val learned = rowSession(4, bound = 6)
        val scanned = linearSession(4, bound = 6)

        for (session in listOf(learned, scanned)) {
            session.pinIntAtLeast(0, 1)
            session.pinIntAtLeast(1, 1)
            session.pinIntAtLeast(2, 2)
        }

        assertEquals(scanned.domains(4), learned.domains(4))
    }

    @Test
    fun `a learned row should restore its exact slack after backtracking several levels`() {
        val learned = rowSession(4, bound = 12)
        val scanned = linearSession(4, bound = 12)
        for (session in listOf(learned, scanned)) {
            session.pinIntAtLeast(0, 3)
            session.pinIntAtLeast(1, 3)
            session.pinIntAtLeast(2, 3)
            session.popToLevel(1)
        }

        val result = learned.pinIntAtLeast(3, 4)
        scanned.pinIntAtLeast(3, 4)

        assertIs<PropagationResult.Implied>(result)
        assertEquals(scanned.domains(4), learned.domains(4))
    }

    @Test
    fun `a row admitted above the root should sum the restored bounds after backtracking past its admission`() {
        val learned = rowSession(4, bound = 9, admitted = false)
        val scanned = linearSession(4, bound = 9)
        learned.pinIntAtLeast(0, 3)
        learned.pinIntAtLeast(1, 3)
        learned.addLearnedIntegerRow(row(4, bound = 9), lbd = 2)
        learned.popToLevel(1)
        scanned.pinIntAtLeast(0, 3)

        for (session in listOf(learned, scanned)) session.pinIntAtLeast(2, 4)

        assertEquals(scanned.domains(4), learned.domains(4))
    }

    @Test
    fun `a cancelled first sum should leave the fixpoint cancelled and resume to the full scan`() {
        val size = SYNC_SIZE
        val pinned = 2
        var stopAfterPolls = -1
        val learned = rowSession(size, bound = pinned.toLong(), admitted = false,
            cancellation = ExecutionControl { stopAfterPolls >= 0 && stopAfterPolls-- == 0 })
        val scanned = linearSession(size, bound = pinned.toLong())
        for (v in 0 until pinned) {
            learned.pinIntAtLeast(v, 1)
            scanned.pinIntAtLeast(v, 1)
        }

        stopAfterPolls = 0
        learned.addLearnedIntegerRow(row(size, bound = pinned.toLong()), lbd = 2)
        val cancelled = learned.fixpointCancelled
        stopAfterPolls = -1
        learned.explanationState.runCancelled = false
        learned.popToLevel(pinned - 1)
        learned.pinIntAtLeast(pinned - 1, 1)

        assertTrue(cancelled)
        assertFalse(learned.fixpointCancelled)
        assertEquals(scanned.domains(size), learned.domains(size))
    }

    private fun row(size: Int, bound: Long): IntegerConflictRow {
        val terms = IntArray(size) { it }
        val linear = LinearPropagator(intArrayOf(), terms, LongArray(size) { 1L }, terms, LinearOp.LE, bound)
        return requireNotNull(IntegerConflictRow.source(linear, useLo = true))
    }

    private fun problem(size: Int, extra: List<Factor>): Problem = Problem(0, size,
        Array(size) { IntDomain(0, if (size > 4) 1 else 4) },
        (listOf<Factor>(Linear(intArrayOf(1), intArrayOf(0), LinearOp.LE, 4)) + extra).toTypedArray())

    private fun rowSession(
        size: Int,
        bound: Long,
        admitted: Boolean = true,
        cancellation: ExecutionControl = ExecutionControl.Never,
    ): PropagationSession {
        val session = PropagationSession(problem(size, emptyList()), cancellation = cancellation, nativeSat = false)
        session.enableIntegerRowLearning()
        if (admitted) session.addLearnedIntegerRow(row(size, bound), lbd = 2)
        return session
    }

    private fun linearSession(size: Int, bound: Long): PropagationSession = PropagationSession(
        problem(size, listOf(Linear(IntArray(size) { 1 }, IntArray(size) { it }, LinearOp.LE, bound.toInt()))),
        nativeSat = false,
    )

    private fun PropagationSession.domains(size: Int): List<Pair<Long, Long>> =
        List(size) { intDomain(it).min to intDomain(it).max }

    private companion object {
        // A fixpoint polls cancellation once per 64 work checks, so the first sum reaches a poll only over 64 terms.
        const val SYNC_SIZE = 64
    }
}
