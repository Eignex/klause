package com.eignex.klause.backtrack.lp

import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.solver.search.VarRef
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNotNull

class OrdinaryClauseCensusTest {
    @Test
    fun `native reasons can support both sides of a different live split`() {
        val session = PropagationSession(Problem(3, 2, Array(2) { IntDomain(0, 1) }, emptyList()))
        session.pinBool(0, false)
        val guard = Lit.make(0, true)
        val high = session.boundGeLit(1, 1, true)
        val low = session.boundLeLit(1, 0, true)
        val census = OrdinaryClauseCensus()
        census.beginNode(25.0)
        for (positive in listOf(false, true)) {
            census.record(session, intArrayOf(guard, high, Lit.make(1, positive)))
            census.record(session, intArrayOf(guard, low, Lit.make(2, positive)))
        }

        val forecast = census.inspect(VarRef.IntVar(0), session, { if (it is VarRef.IntVar) 0.5 else 0.0 }) { false }

        val rival = assertNotNull(forecast.rival)
        assertEquals(VarRef.IntVar(1), rival.variable)
        assertEquals(0L, rival.split)
    }

    @Test
    fun `ordered threshold implications can refute both sides of a wide split`() {
        val session = PropagationSession(Problem(2, 2, Array(2) { IntDomain(0, 4) }, emptyList()))
        val census = OrdinaryClauseCensus()
        census.beginNode(25.0)
        census.record(session, intArrayOf(session.boundGeLit(1, 2, true), Lit.make(0, true)))
        census.record(session, intArrayOf(session.boundGeLit(1, 3, true), Lit.make(0, false)))
        census.record(session, intArrayOf(session.boundLeLit(1, 1, true), Lit.make(1, true)))
        census.record(session, intArrayOf(session.boundLeLit(1, 0, true), Lit.make(1, false)))

        val forecast = census.inspect(VarRef.IntVar(0), session, { if (it is VarRef.IntVar) 1.5 else 0.0 }) { false }

        val rival = assertNotNull(forecast.rival)
        assertEquals(VarRef.IntVar(1), rival.variable)
        assertEquals(1L, rival.split)
    }

    @Test
    fun `observing native reasons leaves propagation work unchanged`() {
        val session = PropagationSession(Problem(1, 2, Array(2) { IntDomain(0, 4) }, emptyList()))
        val census = OrdinaryClauseCensus()
        census.beginNode(25.0)
        census.record(session, intArrayOf(session.boundGeLit(1, 2, true), Lit.make(0, true)))
        val before = session.work

        census.inspect(VarRef.IntVar(0), session, { 1.5 }) { false }

        assertEquals(before, session.work)
    }
}
