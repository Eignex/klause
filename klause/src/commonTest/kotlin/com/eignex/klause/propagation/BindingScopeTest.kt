package com.eignex.klause.propagation

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Problem
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertNull

class BindingScopeTest {
    @Test
    fun `a clause learned under a binding should retire with it after a later one was reclaimed`() {
        val session = PropagationSession(Problem(6, 0, emptyArray(), arrayOf(Clause(intArrayOf(8, 10)))))
        session.addLearnedClause(Clause(intArrayOf(8, 6)), 2)
        session.pinBool(5, true)
        session.beginBindingScope(session.decisionLevel)
        session.addLearnedClause(Clause(intArrayOf(0, 2)), 2)
        session.addLearnedClause(Clause(intArrayOf(4, 6)), 2)
        val retired = session.maintainCapWindow(1, 1_000_000L, 1_000_000L, { false }, canDrop = { it == 2 }) { false }
        assertEquals(1, retired)
        session.reclaimLearnedMemory(Long.MAX_VALUE, maxWork = 1_000_000L)
        session.popToLevel(0)
        session.endBindingScope()

        session.pinBool(0, false)

        assertNull(session.boolValue(1))
    }

    @Test
    fun `a clause learned under a binding should retire with it after compaction`() {
        for (native in listOf(false, true)) {
            val session = PropagationSession(Problem(6, 0, emptyArray(),
                arrayOf(Clause(intArrayOf(8, 10)))), nativeSat = native)
            assertEquals(native, session.usesNativeSat)
            session.addLearnedClause(Clause(intArrayOf(4, 6)), 2)
            session.pinBool(5, true)
            session.beginBindingScope(session.decisionLevel)
            session.addLearnedClause(Clause(intArrayOf(0, 2)), 2)
            session.forgetLearnedClauses { index, _ -> index != 0 }
            session.popToLevel(0)
            session.endBindingScope()

            session.pinBool(0, false)

            assertNull(session.boolValue(1), "nativeSat=$native")
        }
    }

    @Test
    fun `propagating after a retraction below the binding top should fail until the scope ends`() {
        for (native in listOf(false, true)) {
            val session = PropagationSession(Problem(4, 0, emptyArray(),
                arrayOf(Clause(intArrayOf(4, 6)))), nativeSat = native)
            session.pinBool(3, true)
            session.beginBindingScope(session.decisionLevel)
            session.popToLevel(0)

            assertFailsWith<IllegalStateException> { session.pinBool(0, false) }
        }
    }
}
