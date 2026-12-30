package com.eignex.klause.propagation

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.bool.ClausePropagator
import com.eignex.klause.factor.litVars
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Problem
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.storage.borrowBackingArray
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class GeneralWatchReclamationTest {
    @Test
    fun `bounded cleanup preserves a base posting and its blocker in staged storage`() {
        val problem = Problem(4, 0, emptyArray(), arrayOf(Clause(intArrayOf(0, 2))))
        val preparation = PropagationPreparation(problem, ExecutionControl.Never, 0, false)
        val session = assertNotNull((1..1000).firstNotNullOfOrNull { preparation.advance() })
        val state = session.explanationState
        repeat(8) { session.addLearnedClause(Clause(intArrayOf(0, 4)), 9) }
        session.maintainCapWindow(0, 65_536L, 4096L, { false }) { false }
        val generation = session.learnedRetirementGeneration

        repeat(32) {
            val before = session.work
            session.compactLearnedClauses(256L, 256L, { false }) { _, _ -> true }
            assertTrue(session.work - before <= 256L)
        }

        assertEquals(1, state.watches.postingSize(0))
        assertEquals(0, state.watches.factorAt(0, 0))
        assertEquals(2, state.watches.blockerAt(0, 0))
        assertEquals(0, state.watches.pos.getOrDefault(packWatch(0, 0), -1))
        assertEquals(0, state.watches.postingSize(4))
        assertEquals(generation, session.learnedRetirementGeneration)
    }

    @Test
    fun `cancelled cleanup should resume from the same watcher generation`() {
        val session = clauseSession(6, Clause(intArrayOf(8, 10)), nativeSat = false)
        val state = session.explanationState
        repeat(64) {
            val lits = intArrayOf(0, 2)
            val fid = state.addLearnedClause(ClausePropagator(lits.litVars(), IntArray(0), lits), 9)
            state.runToFixpoint(allFactors = false, initialFactor = fid)
        }
        session.maintainCapWindow(0, 65_536L, 1_048_576L, { false }) { false }
        val before = state.watches.byLit[0].size
        val stopAt = session.work + 4L

        session.compactLearnedClauses(256L, 256L, { session.work >= stopAt }) { _, _ -> true }

        assertEquals(before, state.watches.byLit[0].size)
        repeat(128) { session.compactLearnedClauses(256L, 256L, { false }) { _, _ -> true } }
        assertEquals(0, state.watches.byLit[0].size)
    }

    @Test
    fun `a moved live watch should not hide retired entries in the scanned prefix`() {
        val session = clauseSession(6, Clause(intArrayOf(8, 10)), nativeSat = false)
        val state = session.explanationState
        val survivor = intArrayOf(0, 2, 4)
        val survivorFid = state.addLearnedClause(
            ClausePropagator(survivor.litVars(), IntArray(0), survivor), 2, permanent = true,
        )
        state.runToFixpoint(allFactors = false, initialFactor = survivorFid)
        repeat(64) {
            val lits = intArrayOf(0, 2)
            val fid = state.addLearnedClause(ClausePropagator(lits.litVars(), IntArray(0), lits), 9)
            state.runToFixpoint(allFactors = false, initialFactor = fid)
        }
        session.maintainCapWindow(0, 65_536L, 1_048_576L, { false }) { false }
        session.compactLearnedClauses(32L, 256L, { false }) { _, _ -> true }

        session.pinBool(0, false)
        repeat(128) { session.compactLearnedClauses(256L, 256L, { false }) { _, _ -> true } }

        assertEquals(0, session.explanationState.watches.byLit[0].size)
        session.pinBool(1, false)
        assertEquals(true, session.boolValue(2))
    }

    @Test
    fun `bound atom postings should release retired factors under small grants`() {
        val session = PropagationSession(Problem(0, 1, arrayOf(IntDomain(0, 10)), emptyArray()), nativeSat = false)
        val state = session.explanationState
        val ge = session.boundGeLit(0, 5, positive = true)
        val le = session.boundLeLit(0, 7, positive = true)
        repeat(32) {
            val lits = intArrayOf(ge, le)
            val fid = state.addLearnedClause(ClausePropagator(lits.litVars(), IntArray(0), lits), 9)
            state.runToFixpoint(allFactors = false, initialFactor = fid)
        }
        repeat(8) { session.maintainCapWindow(0, 65_536L, 1_048_576L, { false }) { false } }
        assertEquals(0, session.activeLearnedClauseCount)

        repeat(64) { session.compactLearnedClauses(256L, 256L, { false }) { _, _ -> true } }

        for (posting in state.atoms.watchersByLit) assertEquals(0, posting?.size ?: 0)
    }

    @Test
    fun `a missing live back pointer should leave full compaction available`() {
        val session = clauseSession(6, Clause(intArrayOf(8, 10)), nativeSat = false)
        val state = session.explanationState
        val retired = intArrayOf(0, 2)
        val retiredFid = state.addLearnedClause(ClausePropagator(retired.litVars(), IntArray(0), retired), 9)
        state.runToFixpoint(allFactors = false, initialFactor = retiredFid)
        val kept = intArrayOf(0, 2, 4)
        val keptFid = state.addLearnedClause(ClausePropagator(kept.litVars(), IntArray(0), kept), 2, permanent = true)
        state.runToFixpoint(allFactors = false, initialFactor = keptFid)
        session.maintainCapWindow(0, 65_536L, 1_048_576L, { false }) { false }
        state.watches.pos.remove(packWatch(session.problem.numFactors + 1, 0))

        session.forgetLearnedClauses { _, _ -> true }

        assertEquals(1, session.learnedClauseCount)
        session.pinBool(0, false)
        session.pinBool(1, false)
        assertEquals(true, session.boolValue(2))
    }

    @Test
    fun `large surviving postings should trim independently within default grants`() {
        val base = intArrayOf(0, 2)
        val session = clauseSession(4, Clause(intArrayOf(4, 6)), nativeSat = false)
        val state = session.explanationState
        repeat(20_000) {
            val fid = state.addLearnedClause(
                ClausePropagator(base.litVars(), IntArray(0), base.copyOf()), 2, permanent = true,
            )
            state.runToFixpoint(allFactors = false, initialFactor = fid)
        }
        repeat(1024) {
            val fid = state.addLearnedClause(ClausePropagator(base.litVars(), IntArray(0), base.copyOf()), 9)
            state.runToFixpoint(allFactors = false, initialFactor = fid)
        }
        repeat(8) { session.maintainCapWindow(0, 65_536L, 1_048_576L, { false }) { false } }
        val watches = session.explanationState.watches
        val before = watches.byLit[0].borrowBackingArray().size

        repeat(32) {
            val work = session.work
            session.compactLearnedClauses(65_536L, 1_048_576L, { false }) { _, _ -> true }
            assertTrue(session.work - work <= 65_536L)
        }

        assertEquals(20_000, session.activeLearnedClauseCount)
        assertEquals(20_000, watches.byLit[0].size)
        assertTrue(watches.byLit[0].borrowBackingArray().size < before)
        assertEquals(20_000, watches.byLit[0].borrowBackingArray().size)
        assertEquals(20_000, watches.blockersByLit[0].borrowBackingArray().size)
        session.pinBool(0, false)
        assertEquals(true, session.boolValue(1))
    }
}
