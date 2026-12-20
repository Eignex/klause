package com.eignex.klause.propagation

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.LinearPropagator
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem
import com.eignex.klause.util.SharingMemoryStatus
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class SharingMemoryTest {
    @Test
    fun `scratch exhaustion preserves an active reason through compaction`() {
        for (native in listOf(false, true)) {
            val session = PropagationSession(Problem(4, 0, emptyArray(),
                arrayOf(Clause(intArrayOf(6, 7)))), nativeSat = native)
            assertEquals(native, session.usesNativeSat)
            session.addLearnedClause(Clause(intArrayOf(0, 2)), 2)
            session.pinBool(0, false)

            val sample = session.sharingMemory(maxScratchEntries = 0)
            session.forgetLearnedClauses { _, _ -> false }

            assertEquals(SharingMemoryStatus.PARTIAL, sample.status)
            assertEquals(0, sample.scratchEntries)
            assertEquals(true, session.boolValue(1))
            assertEquals(1, session.learnedClauseCount)
            assertNotNull(session.boolReasonClause(1))
        }
    }

    @Test
    fun `partial observation preserves an integer reason saved in undo history`() {
        val session = PropagationSession(Problem(1, 1, arrayOf(IntDomain(0, 10)),
            arrayOf(Linear(intArrayOf(1), intArrayOf(0), LinearOp.LE, 10))))
        session.addLearnedClause(Clause(intArrayOf(0, 1)), 4)
        val row = requireNotNull(IntegerConflictRow.source(
            LinearPropagator(intArrayOf(), intArrayOf(0), longArrayOf(1), intArrayOf(0), LinearOp.LE, 8),
            useLo = true))
        session.addLearnedIntegerRow(row, 2)
        session.pinIntAtMost(0, 4)
        val complete = session.sharingMemory()
        assertEquals(SharingMemoryStatus.COMPLETE, complete.status)
        assertEquals(1L, assertNotNull(complete.completeValues).getValue("reasonProtectedObjects"))

        val sample = session.sharingMemory(maxScratchEntries = 1)
        session.forgetLearnedClauses { _, _ -> false }
        session.popLast()

        assertEquals(SharingMemoryStatus.PARTIAL, sample.status)
        assertTrue(sample.scratchEntries <= 1)
        assertEquals(IntDomain(0, 8), session.intDomain(0))
        assertIs<LearnedIntegerPropagator>(session.explanationState.factorAt(1))
    }
}
