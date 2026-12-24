package com.eignex.klause.propagation

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Problem
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class NativeWatchReclamationTest {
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
    fun `small compaction grants should release watches without remapping learned handles`() {
        val session = clauseSession(6, Clause(intArrayOf(8, 10)), nativeSat = true)
        repeat(64) { session.addLearnedClause(Clause(intArrayOf(0, 2)), 9) }
        session.maintainCapWindow(0, 65_536L, 1_048_576L, { false }) { false }
        val generation = session.learnedRetirementGeneration

        repeat(160) {
            val before = session.work
            session.compactLearnedClauses(40L, 1_048_576L, { false }) { _, _ -> true }
            assertTrue(session.work - before <= 40L)
        }

        assertTrue(cleanupFinished(session))
        assertEquals(generation, session.learnedRetirementGeneration)
    }

    @Test
    fun `bounded watch reclamation should preserve a permanent clause`() {
        val session = clauseSession(6, Clause(intArrayOf(8, 10)), nativeSat = true)
        session.addLearnedClause(Clause(intArrayOf(0, 2)), 9, permanent = true)
        repeat(64) { session.addLearnedClause(Clause(intArrayOf(4, 6)), 9) }
        session.maintainCapWindow(0, 65_536L, 1_048_576L, { false }) { false }
        repeat(80) { session.compactLearnedClauses(40L, 1_048_576L, { false }) { _, _ -> true } }

        session.pinBool(0, false)

        assertEquals(true, session.boolValue(1))
    }

    @Test
    fun `thousands of retired rows should release watch capacity under production grants`() {
        for (rows in listOf(4000, 20_000)) {
            val session = clauseSession(6, Clause(intArrayOf(8, 10)), nativeSat = true)
            repeat(rows) { session.addLearnedClause(Clause(intArrayOf(0, 2)), 9) }
            repeat(40) { session.maintainCapWindow(0, 65_536L, 1_048_576L, { false }) { false } }
            assertEquals(0, session.activeLearnedClauseCount)

            repeat(40) {
                val before = session.work
                session.compactLearnedClauses(65_536L, 1_048_576L, { false }) { _, _ -> true }
                assertTrue(session.work - before <= 65_536L)
            }

            assertTrue(cleanupFinished(session), "rows=$rows")
        }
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
}
