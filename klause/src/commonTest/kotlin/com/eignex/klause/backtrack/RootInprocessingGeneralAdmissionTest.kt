package com.eignex.klause.backtrack

import com.eignex.klause.boolProblem
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.bool.PseudoBoolean
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.Problem
import com.eignex.klause.model.PbOp
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.propagation.bake
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertNull
import kotlin.test.assertTrue

class RootInprocessingGeneralAdmissionTest {
    private val gated = BacktrackParams(
        randomSeed = 0L,
        rootProbeBatch = 1, rootProbeImplications = false, rootProbeGeneralGate = true,
    )

    @Test
    fun `General admission should finish its initial global batch before restricting probes`() {
        for (native in listOf(false, true)) {
            val (openFirst, openSecond) = twoBatchWork(native, gate = false)
            val (gatedFirst, gatedSecond) = twoBatchWork(native, gate = true)

            assertEquals(openFirst, gatedFirst)
            if (native) assertEquals(openSecond, gatedSecond) else assertTrue(gatedSecond < openSecond)
        }
    }

    private fun twoBatchWork(native: Boolean, gate: Boolean): List<Long> {
        val session = rootSession(native, intArrayOf(0, 2, 4))
        val pass = RootProbingPass()
        val params = BacktrackParams(randomSeed = 0L, rootProbeBatch = 2,
            rootProbeImplications = false, rootProbeGeneralGate = gate)
        return List(2) {
            val before = session.work
            pass.run(session, params, null)
            assertEquals(0, session.decisionLevel)
            assertEquals(0, session.learnedClauseCount)
            session.work - before
        }
    }

    @Test
    fun `an empty General neighborhood should retain its productive opposite through an unfunded slice`() {
        val session = generalSession()
        val pass = RootProbingPass()
        val params = BacktrackParams(randomSeed = 0L, rootProbeBatch = 1, rootProbeImplications = false,
            rootProbeGeneralGate = true)
        pass.run(session, params, null)
        session.addLearnedClause(Clause(intArrayOf(2, 4, 6)), 3)
        pass.run(session, params, null)
        assertNull(session.boolValue(1))

        pass.run(session, params, null, containingWork = 1L)
        pass.run(session, params, null)

        assertEquals(false, session.boolValue(1))
        assertEquals(0, session.decisionLevel)
    }

    @Test
    fun `two empty General polarities should leave a later learned literal reachable`() {
        val session = generalSession()
        val pass = RootProbingPass()
        pass.run(session, gated, null)
        session.addLearnedClause(Clause(intArrayOf(0, 2, 4, 6)), 4)

        repeat(5) { pass.run(session, gated, null) }

        assertEquals(false, session.boolValue(1))
        assertEquals(0, session.decisionLevel)
    }

    @Test
    fun `General admission should preserve useful initial probing without binary hints`() {
        val source = Problem(3, 0, emptyArray(), arrayOf<Factor>(
            PseudoBoolean(longArrayOf(1, 1, 1), intArrayOf(0, 2, 4), PbOp.LE, 1),
            PseudoBoolean(longArrayOf(1, 1, 1), intArrayOf(1, 2, 4), PbOp.GE, 2),
        ))
        val session = PropagationSession(source.bake(), nativeSat = false)

        RootProbingPass().run(session, gated, null)

        assertEquals(false, session.boolValue(0))
        assertEquals(0, session.decisionLevel)
    }

    @Test
    fun `General admission should preserve probing with source binaries or root facts`() {
        for ((clauses, implied) in listOf(
            arrayOf(intArrayOf(0, 2), intArrayOf(0, 3)) to 0,
            arrayOf(intArrayOf(1), intArrayOf(0, 2, 4), intArrayOf(0, 2, 5)) to 1,
        )) {
            val session = rootSession(false, *clauses)
            val pass = RootProbingPass()

            repeat(2) { pass.run(session, gated, null) }

            assertEquals(true, session.boolValue(implied))
            assertEquals(0, session.decisionLevel)
        }
    }

    @Test
    fun `General admission should preserve integer endpoint probing`() {
        for (gate in listOf(false, true)) {
            val session = failedLowerBoundSession()

            RootProbingPass().run(session, BacktrackParams(
                randomSeed = 0L,
                rootProbeBatch = 4, rootProbeGeneralGate = gate,
            ), null)

            assertEquals(1L, session.intDomain(0).min)
            assertEquals(0, session.decisionLevel)
        }
    }

    @Test
    fun `General admission should publish a retained implication`() {
        val source = boolProblem(3, PseudoBoolean(longArrayOf(1, 1, 1), intArrayOf(0, 2, 4), PbOp.LE, 1))
        val session = PropagationSession(source.bake(), nativeSat = false)
        val pass = RootProbingPass()
        val params = BacktrackParams(randomSeed = 0L, rootProbeBatch = 1, inprocessingProbeWork = 256L)
        pass.run(session, params, null, containingWork = 87L)
        assertTrue(pass.hasContinuation(session))
        assertEquals(0, session.learnedClauseCount)

        pass.continueAtRoot(session, params.copy(rootProbeGeneralGate = true), null, containingWork = 1024L)

        assertFalse(pass.hasContinuation(session))
        assertEquals(1, session.learnedClauseCount)
        assertEquals(0, session.decisionLevel)
        for (variable in 0..2) assertNull(session.boolValue(variable))
    }

    private fun generalSession(): PropagationSession = PropagationSession(Problem(4, 0, emptyArray(), arrayOf<Factor>(
        PseudoBoolean(longArrayOf(1, 1, 1), intArrayOf(2, 4, 6), PbOp.LE, 1),
        PseudoBoolean(longArrayOf(1, 1, 1), intArrayOf(3, 4, 6), PbOp.GE, 2),
    )).bake(), nativeSat = false)
}
