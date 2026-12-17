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
    fun `covered bound events should not queue a learned row and its fixpoint should match the full scan`() {
        val learned = rowSession(4, bound = 6)
        val scanned = linearSession(4, bound = 6)
        val fires = learned.rowFires()

        for (session in listOf(learned, scanned)) {
            session.pinIntAtLeast(0, 1)
            session.pinIntAtLeast(1, 1)
        }
        val coveredFires = learned.rowFires()
        for (session in listOf(learned, scanned)) session.pinIntAtLeast(2, 2)

        assertEquals(fires, coveredFires)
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
    fun `cancellation inside a row sync should end the fixpoint indeterminate and resume to the full scan`() {
        val size = 130
        var armed = true
        var observed: PropagationSession? = null
        val learned = rowSession(size, bound = 100, admitted = false, cancellation = ExecutionControl {
            val activity = observed?.explanationState?.learned?.integerRows?.lastOrNull()?.activity
            armed && activity != null && !activity.synced && activity.minimum > 0L
        })
        observed = learned
        val scanned = linearSession(size, bound = 100)
        for (v in 0 until 100) {
            learned.pinIntAtLeast(v, 1)
            scanned.pinIntAtLeast(v, 1)
        }

        learned.addLearnedIntegerRow(row(size, bound = 100), lbd = 2)
        val cancelled = learned.fixpointCancelled
        val untouched = learned.intDomain(size - 1).max
        armed = false
        learned.explanationState.runCancelled = false
        learned.popToLevel(99)
        learned.pinIntAtLeast(99, 1)

        assertTrue(cancelled)
        assertEquals(1L, untouched)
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

    private fun PropagationSession.rowFires(): Long = learnedLifecycle()["learningIntegerPostInitialFires"] ?: 0L

    private fun PropagationSession.domains(size: Int): List<Pair<Long, Long>> =
        List(size) { intDomain(it).min to intDomain(it).max }
}
