package com.eignex.klause.propagation

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.LinearOp
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class BoundHistoryTest {
    private fun historyState(problem: Problem, prepared: Boolean): PropagationState {
        val direct = recordingState(problem)
        if (!prepared) return direct
        return PropagationState.preparation(direct.projection, pbLearning = false)
            .asSequence().filterNotNull().last().also { it.undoLogging = true }
    }

    @Test
    fun `a late bound should retain its first reason across opposite moves and sibling branches`() {
        for (lower in listOf(false, true)) {
            val problem = Problem(2, 1, arrayOf(IntDomain(0, 10)), emptyArray())
            val state = recordingState(problem)
            check(state.pinBoolAsDecision(0, true))
            val first = intArrayOf(Lit.make(0, false))
            if (lower) check(state.tightenIntMin(0, 3, first)) else check(state.tightenIntMax(0, 7, first))
            val mark = state.mark()
            val boundary = state.undo.size
            for (sibling in listOf(false, true)) {
                check(state.pinBoolAsDecision(1, sibling))
                val later = intArrayOf(Lit.make(1, !sibling))
                check(state.tightenIntMin(0, 4, later))
                check(state.tightenIntMax(0, 6, later))

                val bound = if (lower) state.atomVarGe(0, 3) else state.atomVarLe(0, 7)
                val atom = bound - problem.numBoolVars

                assertEquals(first.toList(), state.atomAntecedentsDerived(atom)?.toList())
                assertEquals(1, state.atomLevelForConflict(atom))
                assertEquals(if (lower) 3L else 7L, state.boundAt(0, lower, boundary))
                state.undoTo(mark)
            }
        }
    }

    @Test
    fun `hole witnesses should retain their historical position across a bound undo`() {
        for (prepared in listOf(false, true)) {
            val problem = Problem(1, 1, arrayOf(IntDomain(0, 9)), emptyArray())
            val state = historyState(problem, prepared)
            state.levelToDecisionVar.add(0)
            state.currentLevel = 1
            check(state.pinBool(0, true))
            val before = state.undo.size
            val reason = intArrayOf(Lit.make(0, false))
            check(state.excludeIntValue(0, 3, reason))
            val position = state.carvedAt(0, 3)
            val carved = state.mark()
            check(state.tightenIntMin(0, 6))
            val atom = state.atomVarEq(0, 3) - problem.numBoolVars

            state.undoTo(carved)

            assertEquals(position, state.carvedAt(0, 3))
            assertTrue(state.inDomainAt(0, 3, before))
            assertFalse(state.inDomainAt(0, 3, position))
            assertEquals(1, state.holeLevelFor(0, 3))
            assertEquals(reason.toList(), state.holeReasonFor(0, 3)?.toList())
            assertEquals(false, state.atomCurrentTruth(atom))
            assertEquals(reason.toList(), assertNotNull(state.atomAntecedentsDerived(atom)).toList())
        }
    }

    @Test
    fun `hole witnesses should retract before the value is carved in a sibling`() {
        for ((prepared, batch) in listOf(false to false, false to true, true to false, true to true)) {
            val problem = Problem(2, 1, arrayOf(IntDomain(0, 9)), emptyArray())
            val state = historyState(problem, prepared)
            val root = state.mark()
            state.levelToDecisionVar.add(0)
            state.currentLevel = 1
            check(state.pinBool(0, true))
            val original = intArrayOf(Lit.make(0, false))
            if (batch) {
                check(state.excludeIntValues(0, longArrayOf(2, 3, 4), original))
            } else {
                check(state.excludeIntValue(0, 3, original))
            }
            val atom = state.atomVarEq(0, 3) - problem.numBoolVars
            state.undoTo(root)
            for (value in 2L..4L) {
                assertFalse(state.holeHistHas(0, value))
                assertEquals(-1, state.carvedAt(0, value))
                assertEquals(0, state.holeLevelFor(0, value))
                assertNull(state.holeReasonFor(0, value))
            }
            state.levelToDecisionVar.add(1)
            state.currentLevel = 1
            check(state.pinBool(1, true))
            val reason = intArrayOf(Lit.make(1, false))

            check(state.excludeIntValue(0, 3, reason))

            assertTrue(state.holeHistHas(0, 3))
            assertEquals(1, state.atomLevelForConflict(atom))
            assertEquals(reason.toList(), assertNotNull(state.atomAntecedentsDerived(atom)).toList())
        }
    }

    @Test
    fun `root hole membership should preserve gaps across insertion orders`() {
        for (values in listOf(
            longArrayOf(-2, -1, 0, 2, 3),
            longArrayOf(3, 2, 0, -1, -2),
            longArrayOf(-2, 0, -1, 3, 2, -1, 2),
        )) {
            val history = RootHoleHistory()
            values.forEach(history::add)

            for (value in -3L..4L) {
                assertEquals(value in values, value in history, "value $value")
            }
        }
    }

    @Test
    fun `extreme root holes should keep separate neighborhoods`() {
        val history = RootHoleHistory()
        for (value in longArrayOf(Long.MIN_VALUE, Long.MAX_VALUE, Long.MAX_VALUE - 1L, Long.MIN_VALUE + 1L, 0L)) {
            history.add(value)
        }

        assertTrue(Long.MIN_VALUE in history)
        assertTrue(Long.MIN_VALUE + 1L in history)
        assertFalse(Long.MIN_VALUE + 2L in history)
        assertTrue(0L in history)
        assertFalse(Long.MAX_VALUE - 2L in history)
        assertTrue(Long.MAX_VALUE - 1L in history)
        assertTrue(Long.MAX_VALUE in history)
    }

    @Test
    fun `disabled conflict factor collection should skip narrowing history and still unwind recorded entries`() {
        val baseFactors = Array<Factor>(3) { Linear(intArrayOf(1), intArrayOf(0), LinearOp.GE, 0) }
        val problem = Problem(0, 1, arrayOf(IntDomain(0, 9)), baseFactors)
        val state = recordingState(problem)
        // Record one root narrowing factor before undo logging starts, then disable collection during search.
        state.undoLogging = false
        state.currentFactor = 0
        state.boundHistory.recordNarrowingFactor(0, 0, state.undo.size, undoLogging = false)
        state.undoLogging = true
        val root = state.mark()

        state.collectConflictFactors = false
        state.currentLevel = 1
        state.currentFactor = 1
        assertTrue(state.tightenIntMin(0, 2))
        assertTrue(state.excludeIntValue(0, 5))
        assertEquals(1, state.boundHistory.narrowingFactorCount(0))
        state.undoTo(root)

        state.collectConflictFactors = true
        state.currentFactor = 1
        assertTrue(state.tightenIntMin(0, 2))
        assertEquals(2, state.boundHistory.narrowingFactorCount(0))
        val mid = state.mark()
        state.currentFactor = 2
        assertTrue(state.excludeIntValue(0, 5))
        assertEquals(3, state.boundHistory.narrowingFactorCount(0))

        state.undoTo(mid)
        assertEquals(2, state.boundHistory.narrowingFactorCount(0))
        state.undoTo(root)
        assertEquals(1, state.boundHistory.narrowingFactorCount(0))
    }
}
