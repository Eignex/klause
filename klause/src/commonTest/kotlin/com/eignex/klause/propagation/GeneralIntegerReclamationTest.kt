package com.eignex.klause.propagation

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem
import com.eignex.util.numbers.bigIntOf
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class GeneralIntegerReclamationTest {
    @Test
    fun `an empty integer cache should release event ownership beside a growing permanent floor`() {
        val session = PropagationSession(Problem(6, 1, arrayOf(IntDomain(0, 10)),
            arrayOf(Linear(intArrayOf(1), intArrayOf(0), LinearOp.LE, 10))), nativeSat = false)
        val row = atMostRow(intArrayOf(0), longArrayOf(1), 10)
        repeat(64) { session.addLearnedIntegerRow(row, 9) }
        session.maintainCapWindow(0, 65_536L, 1_048_576L, { false }) { false }
        assertEquals(0, session.activeLearnedClauseCount)
        val floor = Clause(intArrayOf(8, 10))
        repeat(4000) { session.addLearnedClause(floor, 2, permanent = true) }
        val state = session.explanationState
        assertNull(state.learned.integerRows)
        assertNotNull(state.intEvents.overflow)
        val generation = session.learnedRetirementGeneration
        val before = session.work

        session.compactLearnedClauses(16L, 256L, { false }) { _, _ -> true }

        assertTrue(session.work - before <= 16L)
        assertNull(state.intEvents.overflow)
        assertEquals(4000, session.activeLearnedClauseCount)
        assertEquals(generation, session.learnedRetirementGeneration)
        session.pinBool(4, false)
        assertEquals(true, session.boolValue(5))
        val next = atMostRow(intArrayOf(0), longArrayOf(1), 8)
        session.addLearnedIntegerRow(next, 2)
        assertNotNull(state.intEvents.overflow)
        assertEquals(IntDomain(0, 8), session.intDomain(0))
    }

    @Test
    fun `an empty integer cache should keep the held objective cutoff awake`() {
        val session = PropagationSession(Problem(0, 2, Array(2) { IntDomain(0, 10) }, emptyList()), nativeSat = false)
        session.holdObjectiveCutoff(longArrayOf(), longArrayOf(1, 1))
        session.tightenObjectiveCutoff(bigIntOf(5))

        session.compactLearnedClauses(65_536L, 1_048_576L, { false }) { _, _ -> false }
        session.pinIntAtLeast(0, 4)

        assertEquals(1L, session.intDomain(1).max)
    }

    @Test
    fun `cancellation after funding should preserve an empty integer event owner until retry`() {
        val session = PropagationSession(Problem(0, 1, arrayOf(IntDomain(0, 10)),
            arrayOf(Linear(intArrayOf(1), intArrayOf(0), LinearOp.LE, 10))), nativeSat = false)
        val row = atMostRow(intArrayOf(0), longArrayOf(1), 10)
        session.addLearnedIntegerRow(row, 9)
        session.maintainCapWindow(0, 65_536L, 1_048_576L, { false }) { false }
        assertEquals(0, session.activeLearnedClauseCount)
        val events = assertNotNull(session.explanationState.intEvents.overflow)
        val stopAt = session.work + 16L

        session.compactLearnedClauses(16L, 256L, { session.work >= stopAt }) { _, _ -> true }

        assertEquals(events, session.explanationState.intEvents.overflow)
        session.compactLearnedClauses(16L, 256L, { false }) { _, _ -> true }
        assertNull(session.explanationState.intEvents.overflow)
    }

    @Test
    fun `a surviving integer row should still propagate after cleanup under a small grant`() {
        val session = PropagationSession(Problem(0, 2, Array(2) { IntDomain(0, 10) },
            arrayOf(Linear(intArrayOf(1), intArrayOf(0), LinearOp.LE, 10))), nativeSat = false)
        val live = atMostRow(intArrayOf(0, 1), longArrayOf(1, 1), 8)
        val unused = atMostRow(intArrayOf(0), longArrayOf(1), 10)
        session.addLearnedIntegerRow(live, 2)
        repeat(63) { session.addLearnedIntegerRow(unused, 9) }
        session.maintainCapWindow(1, 65_536L, 1_048_576L, { false }) { it == 0 }
        val rows = assertNotNull(session.explanationState.learned.integerRows)
        assertEquals(1, rows.size)
        assertTrue(rows.trimmingWork > 0L)
        val generation = session.learnedRetirementGeneration
        val before = session.work

        session.compactLearnedClauses(3L, 8L, { false }) { _, _ -> true }

        assertTrue(session.work - before <= 3L)
        assertEquals(0L, rows.trimmingWork)
        assertEquals(1, rows.size)
        assertNotNull(session.explanationState.intEvents.overflow)
        assertEquals(generation, session.learnedRetirementGeneration)
        session.pinInt(1, 7L)
        assertEquals(IntDomain(0, 1), session.intDomain(0))
    }

    @Test
    fun `nonempty integer event cleanup should release retired entries beside a permanent floor`() {
        val session = PropagationSession(Problem(6, 66, Array(66) { IntDomain(0, 10) },
            arrayOf(Linear(intArrayOf(1), intArrayOf(0), LinearOp.LE, 10))), nativeSat = false)
        val live = atMostRow(intArrayOf(0, 1), longArrayOf(1, 1), 8)
        session.addLearnedIntegerRow(live, 2)
        val state = session.explanationState
        val events = assertNotNull(state.intEvents.overflow)
        val bytes = events.primitiveCapacityBytes
        val references = events.referenceCapacity
        val reason = state.intMaxReason[0]
        repeat(64) { variable ->
            val row = atMostRow(intArrayOf(variable + 2), longArrayOf(1), 10)
            session.addLearnedIntegerRow(row, 9)
        }
        repeat(8) { session.maintainCapWindow(0, 65_536L, 1_048_576L, { false }) { false } }
        val floor = Clause(intArrayOf(8, 10))
        repeat(4000) { session.addLearnedClause(floor, 2, permanent = true) }
        val generation = session.learnedRetirementGeneration

        repeat(256) {
            val work = session.work
            session.compactLearnedClauses(256L, 256L, { false }) { _, _ -> true }
            assertTrue(session.work - work <= 256L)
        }

        assertEquals(2, events.size)
        assertEquals(bytes, events.primitiveCapacityBytes)
        assertEquals(references, events.referenceCapacity)
        assertEquals(reason, state.intMaxReason[0])
        assertEquals(generation, session.learnedRetirementGeneration)
        session.pinInt(1, 7L)
        assertEquals(IntDomain(0, 1), session.intDomain(0))
    }

    @Test
    fun `growing integer retirements should release event ownership at an unchanged root`() {
        val session = PropagationSession(Problem(6, 66, Array(66) { IntDomain(0, 10) },
            arrayOf(Linear(intArrayOf(1), intArrayOf(0), LinearOp.LE, 10))), nativeSat = false)
        val live = atMostRow(intArrayOf(0, 1), longArrayOf(1, 1), 8)
        session.addLearnedIntegerRow(live, 2)
        val state = session.explanationState
        val events = assertNotNull(state.intEvents.overflow)
        val bytes = events.primitiveCapacityBytes
        val references = events.referenceCapacity
        val floor = Clause(intArrayOf(8, 10))
        repeat(20_000) { session.addLearnedClause(floor, 2, permanent = true) }
        val generation = session.learnedRetirementGeneration

        repeat(3) {
            repeat(64) { variable ->
                val row = atMostRow(intArrayOf(variable + 2), longArrayOf(1), 10)
                session.addLearnedIntegerRow(row, 9)
            }
            repeat(8) { session.maintainCapWindow(0, 32_768L, 4096L, { false }) { false } }
            repeat(64) {
                val work = session.work
                session.compactLearnedClauses(32_768L, 4096L, { false }) { _, _ -> true }
                assertTrue(session.work - work <= 32_768L)
            }
            assertEquals(2, events.size)
            assertEquals(bytes, events.primitiveCapacityBytes)
            assertEquals(references, events.referenceCapacity)
            assertEquals(20_001, session.activeLearnedClauseCount)
            assertEquals(generation, session.learnedRetirementGeneration)
        }
        session.pinInt(1, 7L)
        assertEquals(IntDomain(0, 1), session.intDomain(0))
        session.releaseRetainedState()
        assertEquals(0, session.learnedClauseCount)
    }

    @Test
    fun `small scratch retirement should preserve current and historical integer reasons`() {
        val session = PropagationSession(Problem(6, 2, Array(2) { IntDomain(0, 10) },
            arrayOf(Linear(intArrayOf(1), intArrayOf(0), LinearOp.LE, 10))), nativeSat = false)
        val first = atMostRow(intArrayOf(0), longArrayOf(1), 8)
        val second = atMostRow(intArrayOf(0), longArrayOf(1), 6)
        val unused = atMostRow(intArrayOf(1), longArrayOf(1), 10)
        session.addLearnedIntegerRow(first, 9)
        session.addLearnedIntegerRow(second, 9)
        session.addLearnedIntegerRow(unused, 9)
        val floor = Clause(intArrayOf(8, 10))
        repeat(64) { session.addLearnedClause(floor, 2, permanent = true) }
        val state = session.explanationState
        val reason = state.intMaxReason[0]

        repeat(64) {
            val work = session.work
            session.maintainCapWindow(0, 256L, 64L, { false }) { false }
            assertTrue(session.work - work <= 256L)
        }

        assertEquals(66, session.activeLearnedClauseCount)
        assertEquals(2, assertNotNull(state.learned.integerRows).size)
        assertEquals(reason, state.intMaxReason[0])
        assertEquals(IntDomain(0, 6), session.intDomain(0))
    }

    @Test
    fun `cancelled cleanup of a paged integer cache should finish on retry and keep its live row`() {
        val session = PropagationSession(Problem(0, 2, Array(2) { IntDomain(0, 10) },
            arrayOf(Linear(intArrayOf(1), intArrayOf(0), LinearOp.LE, 10))), nativeSat = false)
        val live = atMostRow(intArrayOf(0, 1), longArrayOf(1, 1), 8)
        val unused = atMostRow(intArrayOf(0), longArrayOf(1), 10)
        session.addLearnedIntegerRow(live, 2)
        repeat(255) { session.addLearnedIntegerRow(unused, 9) }
        session.maintainCapWindow(1, 65_536L, 1_048_576L, { false }) { it == 0 }
        val rows = assertNotNull(session.explanationState.learned.integerRows)
        assertEquals(1, rows.size)
        val stopAt = session.work + 7L

        session.compactLearnedClauses(7L, 8L, { session.work >= stopAt }) { _, _ -> true }

        assertEquals(stopAt, session.work)
        assertTrue(rows.trimmingWork > 0L)
        session.compactLearnedClauses(7L, 8L, { false }) { _, _ -> true }
        assertEquals(0L, rows.trimmingWork)
        session.pinInt(1, 7L)
        assertEquals(IntDomain(0, 1), session.intDomain(0))
    }
}
