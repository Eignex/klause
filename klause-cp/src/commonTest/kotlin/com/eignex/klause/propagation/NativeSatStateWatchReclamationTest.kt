package com.eignex.klause.propagation

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Problem
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class NativeSatStateWatchReclamationTest {
    @Test
    fun `a completed cleanup scan should stay complete until another clause retires`() {
        val session = clauseSession(6, Clause(intArrayOf(8, 10)), nativeSat = true)
        repeat(64) { session.addLearnedClause(Clause(intArrayOf(0, 2)), 9) }
        session.maintainCapWindow(0, 65_536L, 1_048_576L, { false }) { false }
        repeat(160) { session.compactLearnedClauses(40L, 1_048_576L, { false }) { _, _ -> true } }

        assertTrue(cleanupFinished(session))
        repeat(64) { session.addLearnedClause(Clause(intArrayOf(0, 2)), 9) }
        session.maintainCapWindow(0, 65_536L, 1_048_576L, { false }) { false }
        repeat(160) { session.compactLearnedClauses(40L, 1_048_576L, { false }) { _, _ -> true } }
        assertTrue(cleanupFinished(session))
    }

    @Test
    fun `cancelled watch cleanup should resume without changing its retained generation`() {
        val session = clauseSession(6, Clause(intArrayOf(8, 10)), nativeSat = true)
        repeat(64) { session.addLearnedClause(Clause(intArrayOf(0, 2)), 9) }
        session.maintainCapWindow(0, 65_536L, 1_048_576L, { false }) { false }
        val generation = session.learnedRetirementGeneration
        val stopAt = session.work + 4L

        session.compactLearnedClauses(40L, 1_048_576L, { session.work >= stopAt }) { _, _ -> true }
        val unfinished = !cleanupFinished(session)
        repeat(160) { session.compactLearnedClauses(40L, 1_048_576L, { false }) { _, _ -> true } }

        assertTrue(unfinished)
        assertTrue(cleanupFinished(session))
        assertEquals(generation, session.learnedRetirementGeneration)
    }

    @Test
    fun `permanent floors should permit metadata page release within ordinary small grants`() {
        for (permanentCount in listOf(4000, 20_000)) {
            val base = Clause(intArrayOf(8, 10))
            val session = PropagationSession(Problem(6, 0, emptyArray(), arrayOf(base)), nativeSat = true)
            repeat(permanentCount) { session.addLearnedClause(base, 2, permanent = true) }
            repeat(64) { session.addLearnedClause(Clause(intArrayOf(0, 2)), 9) }
            repeat(8) { session.maintainCapWindow(0, 32_768L, 4096L, { false }) { false } }
            val generation = session.learnedRetirementGeneration

            repeat(32) {
                val before = session.work
                session.compactLearnedClauses(32_768L, 4096L, { false }) { _, _ -> true }
                assertTrue(session.work - before <= 32_768L)
            }

            assertEquals(permanentCount, session.activeLearnedClauseCount)
            assertTrue(cleanupFinished(session))
            assertEquals(generation, session.learnedRetirementGeneration)
            session.pinBool(4, false)
            assertEquals(true, session.boolValue(5))
        }
    }

    @Test
    fun `appended retirements should resume metadata cleanup while retaining a live reason`() {
        val base = Clause(intArrayOf(8, 10))
        val session = clauseSession(6, base, Clause(intArrayOf(1)), nativeSat = true)
        repeat(16) { session.addLearnedClause(base, 2, permanent = true) }
        session.addLearnedClause(Clause(intArrayOf(0, 2)), 9)
        val reason = assertNotNull(session.boolReasonClause(1)).toList()
        val generation = session.learnedRetirementGeneration
        repeat(3) {
            repeat(64) { session.addLearnedClause(Clause(intArrayOf(4, 6)), 9) }
            repeat(8) { session.maintainCapWindow(0, 32_768L, 4096L, { false }) { false } }
            repeat(8) { session.compactLearnedClauses(40L, 256L, { false }) { _, _ -> true } }
        }
        assertEquals(17, session.activeLearnedClauseCount)
        val stopAt = session.work + 4L

        session.compactLearnedClauses(40L, 256L, { session.work >= stopAt }) { _, _ -> true }
        val unfinished = !cleanupFinished(session)
        repeat(1024) {
            val work = session.work
            session.compactLearnedClauses(40L, 256L, { false }) { _, _ -> true }
            assertTrue(session.work - work <= 40L)
        }

        assertTrue(unfinished)
        assertTrue(cleanupFinished(session))
        assertEquals(17, session.activeLearnedClauseCount)
        assertEquals(generation, session.learnedRetirementGeneration)
        assertEquals(reason, assertNotNull(session.boolReasonClause(1)).toList())
        session.pinBool(4, false)
        session.popLast()
        assertEquals(reason, assertNotNull(session.boolReasonClause(1)).toList())
    }

    @Test
    fun `retired watch sweeps after a large peak should stay bounded by live postings`() {
        val baseline = clauseSession(6, Clause(intArrayOf(8, 10)), nativeSat = true)
        baseline.addLearnedClause(Clause(intArrayOf(0, 2)), 2, permanent = true)
        baseline.addLearnedClause(Clause(intArrayOf(0, 4)), 9)
        baseline.maintainCapWindow(0, 65_536L, 1_048_576L, { false }) { false }
        val baselineBefore = baseline.work
        baseline.pinBool(0, false)
        val baselineSweepWork = baseline.work - baselineBefore
        assertEquals(true, baseline.boolValue(1))
        baseline.popLast()

        val peaked = clauseSession(6, Clause(intArrayOf(8, 10)), nativeSat = true)
        peaked.addLearnedClause(Clause(intArrayOf(0, 2)), 2, permanent = true)
        repeat(4_097) { peaked.addLearnedClause(Clause(intArrayOf(0, 4)), 9) }
        repeat(4) { peaked.maintainCapWindow(0, 10_000_000L, 10_000_000L, { false }) { false } }
        assertEquals(1, peaked.activeLearnedClauseCount)
        peaked.pinBool(0, false)
        assertEquals(true, peaked.boolValue(1))
        peaked.popLast()

        repeat(8) {
            peaked.addLearnedClause(Clause(intArrayOf(0, 4)), 9)
            peaked.maintainCapWindow(0, 65_536L, 1_048_576L, { false }) { false }
            val before = peaked.work
            peaked.pinBool(0, false)
            val sweepWork = peaked.work - before
            assertEquals(true, peaked.boolValue(1))
            peaked.popLast()
            assertTrue(sweepWork <= baselineSweepWork * 2L)
        }
    }
}
