package com.eignex.klause.propagation

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.bigIntOf
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNull
import kotlin.test.assertTrue

class ObjectiveCutoffPropagatorTest {
    private fun twoTerms(vararg factors: Linear): PropagationSession =
        PropagationSession(Problem(0, 2, Array(2) { IntDomain(0, 10) }, factors.toList()))

    @Test
    fun `a tightened cutoff filters the domain of each integer term`() {
        val session = twoTerms()
        session.holdObjectiveCutoff(longArrayOf(), longArrayOf(3, 2))

        assertIs<PropagationResult.Implied>(session.tightenObjectiveCutoff(bigIntOf(11)))

        assertEquals(3L, session.intDomain(0).max)
        assertEquals(5L, session.intDomain(1).max)
    }

    @Test
    fun `a negative coefficient raises the lower bound of its term`() {
        val session = twoTerms()
        session.holdObjectiveCutoff(longArrayOf(), longArrayOf(1, -2))

        session.tightenObjectiveCutoff(bigIntOf(-14))

        assertEquals(7L, session.intDomain(1).min)
    }

    @Test
    fun `a cutoff over a heavy Boolean pins it to its cheaper value`() {
        val session = PropagationSession(Problem(1, 1, arrayOf(IntDomain(0, 10)), emptyList()))
        session.holdObjectiveCutoff(longArrayOf(-5), longArrayOf(1))

        session.tightenObjectiveCutoff(bigIntOf(-1))

        assertEquals(true, session.boolValue(0))
        assertEquals(4L, session.intDomain(0).max)
    }

    @Test
    fun `a held cutoff without a bound removes no value`() {
        val session = twoTerms()
        session.holdObjectiveCutoff(longArrayOf(), longArrayOf(1, 1))

        val pinned = session.pinIntAtLeast(0, 10)

        assertIs<PropagationResult.Implied>(pinned)
        assertEquals(10L, session.intDomain(1).max)
    }

    @Test
    fun `a cutoff conflict yields an analysed learned clause`() {
        val session = twoTerms(Linear(intArrayOf(1, -1), intArrayOf(0, 1), LinearOp.LE, 0))
        session.holdObjectiveCutoff(longArrayOf(), longArrayOf(1, 1))
        session.tightenObjectiveCutoff(bigIntOf(5))

        val conflict = assertIs<PropagationResult.Unsat>(session.pinIntAtLeast(0, 3))

        assertIs<ConflictAnalyzer.AnalysisResult.LearnedConstraint>(conflict.learnedClause)
    }

    @Test
    fun `a root tightening between searches keeps its deductions across later pops`() {
        val session = twoTerms()
        session.holdObjectiveCutoff(longArrayOf(), longArrayOf(1, 1))
        session.tightenObjectiveCutoff(bigIntOf(12))
        session.pinIntAtLeast(0, 9)
        session.popToLevel(0)
        session.tightenObjectiveCutoff(bigIntOf(8))

        assertIs<PropagationResult.Implied>(session.pinIntAtLeast(0, 6))
        assertEquals(2L, session.intDomain(1).max)
        session.popToLevel(0)

        assertEquals(8L, session.intDomain(1).max)
    }

    @Test
    fun `a non-improving bound at an assumption root keeps the row at its fixpoint`() {
        val session = PropagationSession(Problem(0, 3, Array(3) { IntDomain(0, 10) }, emptyList()))
        session.holdObjectiveCutoff(longArrayOf(), longArrayOf(1, 1))
        session.seed(Assumptions(ints = mapOf(2 to 5L)))
        session.tightenObjectiveCutoff(bigIntOf(8))
        session.pinIntAtLeast(0, 6)
        session.popToLevel(1)

        val repeated = session.tightenObjectiveCutoff(bigIntOf(9))

        assertIs<PropagationResult.Implied>(repeated)
        assertEquals(8L, session.intDomain(0).max)
        assertEquals(8L, session.intDomain(1).max)
    }

    @Test
    fun `cancellation inside the cutoff propagation returns the level to its state before the call`() {
        val terms = 80
        var cancelled = false
        var polls = 0
        val session = PropagationSession(
            Problem(2, terms, Array(terms) { IntDomain(0, 1) }, emptyList()),
            cancellation = ExecutionControl { cancelled && ++polls >= 2 }, propagationCancelFloor = 0,
        )
        session.holdObjectiveCutoff(longArrayOf(1L shl 62, 1L shl 62), LongArray(terms) { 1 })
        cancelled = true

        val result = session.tightenObjectiveCutoff(bigIntOf(0))

        assertNull(result)
        assertFalse(session.fixpointCancelled)
        assertTrue((0 until terms).all { session.intDomain(it).max == 1L })
    }

    @Test
    fun `a cutoff propagation cut by cancellation completes when the bound is propagated again`() {
        val terms = 80
        var cancelled = true
        var polls = 0
        val session = PropagationSession(
            Problem(2, terms, Array(terms) { IntDomain(0, 1) }, emptyList()),
            cancellation = ExecutionControl { cancelled && ++polls >= 2 }, propagationCancelFloor = 0,
        )
        session.holdObjectiveCutoff(longArrayOf(1L shl 62, 1L shl 62), LongArray(terms) { 1 })
        session.tightenObjectiveCutoff(bigIntOf(0))
        cancelled = false

        val result = session.tightenObjectiveCutoff(bigIntOf(0))

        assertIs<PropagationResult.Implied>(result)
        assertTrue((0 until terms).all { session.intDomain(it).max == 0L })
    }
}
