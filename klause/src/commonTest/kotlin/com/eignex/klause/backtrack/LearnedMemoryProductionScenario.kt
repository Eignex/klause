package com.eignex.klause.backtrack

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.PropagationSession
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

internal fun learnedMemoryProductionScenario(cap: Int, native: Boolean) {
    val floor = Clause(intArrayOf(8, 10))
    val problem = Problem(6, 0, emptyArray(), arrayOf(floor, Clause(intArrayOf(1))))
    val session = PropagationSession(problem, nativeSat = native)
    assertEquals(native, session.usesNativeSat)
    repeat(cap - 1) { session.addLearnedClause(floor, 2, permanent = true) }
    session.addLearnedClause(Clause(intArrayOf(0, 2)), 9)
    val reason = assertNotNull(session.boolReasonClause(1)).toList()
    val generation = session.learnedRetirementGeneration
    val rows = session.explanationState.learned.initializedStore
    val params = BacktrackPresets.satOptimized(
        randomSeed = 0L, maxLearnedClauses = if (native) cap else 1, inprocess = false,
    )
    repeat(3) {
        repeat(64) { session.addLearnedClause(Clause(intArrayOf(4, 6)), 9) }
        assertEquals(cap + 64, session.activeLearnedClauseCount)
        repeat(16) {
            val before = session.work
            forgetIfOverCap(session, params)
            assertTrue(session.work - before <= params.learnedMemoryWork)
        }
        assertEquals(cap, session.activeLearnedClauseCount)
        if (native) assertEquals(0L, session.learnedLifecycle().getValue("learnedMetadataPendingRows"))
        else assertFalse(assertNotNull(rows).hasRetiredRows)
        assertEquals(generation, session.learnedRetirementGeneration)
        assertEquals(reason, assertNotNull(session.boolReasonClause(1)).toList())
    }
    session.pinBool(4, false)
    assertEquals(true, session.boolValue(5))
    session.popLast()
    assertEquals(reason, assertNotNull(session.boolReasonClause(1)).toList())
    session.releaseRetainedState()
    assertEquals(0, session.learnedClauseCount)
    val replacement = PropagationSession(problem, nativeSat = native)
    assertEquals(0, replacement.learnedClauseCount)
    replacement.addLearnedClause(Clause(intArrayOf(4, 6)), 9)
    replacement.pinBool(2, false)
    assertEquals(true, replacement.boolValue(3))
}
