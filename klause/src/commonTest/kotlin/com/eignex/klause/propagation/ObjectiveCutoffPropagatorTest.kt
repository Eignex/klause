package com.eignex.klause.propagation

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.bigIntOf
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNotEquals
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
    fun `a cutoff over Boolean terms alone pins each term heavier than the slack`() {
        val session = PropagationSession(Problem(3, 0, emptyArray(), emptyList()))
        session.holdObjectiveCutoff(longArrayOf(4, 1, 1), longArrayOf())

        session.tightenObjectiveCutoff(bigIntOf(2))

        assertEquals(false, session.boolValue(0))
        assertNull(session.boolValue(1))
    }

    @Test
    fun `a conflict through a Boolean-only cutoff learns the negated decision that caused it`() {
        val clauses = listOf(Clause(intArrayOf(Lit.make(1, true), Lit.make(2, true))))
        val session = PropagationSession(Problem(3, 0, emptyArray(), clauses))
        session.holdObjectiveCutoff(longArrayOf(2, 2, 2), longArrayOf())
        session.tightenObjectiveCutoff(bigIntOf(3))

        val conflict = assertIs<PropagationResult.Unsat>(session.pinBool(0, true))

        val learned = assertIs<ConflictAnalyzer.AnalysisResult.Learned>(conflict.learnedClause)
        assertEquals(listOf(Lit.make(0, false)), learned.literals.toList())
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
    fun `a second binding should propagate the cutoff over the terms it leaves free`() {
        val session = PropagationSession(Problem(0, 3, Array(3) { IntDomain(0, 10) }, emptyList()), nativeSat = false)
        session.holdObjectiveCutoff(longArrayOf(), longArrayOf(1, 1, 1))
        session.pinInt(0, 6)
        session.beginBindingScope(session.decisionLevel)
        session.tightenObjectiveCutoff(bigIntOf(8))
        session.popToLevel(0)
        session.endBindingScope()
        session.pinInt(1, 1)
        session.beginBindingScope(session.decisionLevel)
        session.tightenObjectiveCutoff(bigIntOf(8))

        assertIs<PropagationResult.Implied>(session.pinIntAtLeast(2, 5))

        assertEquals(2L, session.intDomain(0).max)
        assertEquals(7L, session.intDomain(2).max)
    }

    @Test
    fun `a direct cutoff conflict under a binding should step back without learning`() {
        val session = PropagationSession(Problem(0, 3, Array(3) { IntDomain(0, 10) }, emptyList()), nativeSat = false)
        session.holdObjectiveCutoff(longArrayOf(), longArrayOf(1, 1, 1))
        session.pinInt(0, 6)
        session.beginBindingScope(session.decisionLevel)
        session.tightenObjectiveCutoff(bigIntOf(9))
        session.pinIntAtLeast(1, 2)

        val conflict = assertIs<PropagationResult.Unsat>(session.pinIntAtLeast(2, 2))

        assertNull(conflict.learnedClause)
    }

    @Test
    fun `an indirect conflict through a binding residual should step back without learning`() {
        for (decided in listOf(1, 3)) {
            val linked = listOf(
                Linear(intArrayOf(1, -1), intArrayOf(4 - decided, 4), LinearOp.GE, 0),
                Linear(intArrayOf(1, -1), intArrayOf(5, 4 - decided), LinearOp.GE, 0),
                Linear(intArrayOf(1, -2), intArrayOf(2, 5), LinearOp.GE, 0),
            )
            val session = PropagationSession(Problem(0, 6, Array(6) { IntDomain(0, 10) }, linked), nativeSat = false)
            session.holdObjectiveCutoff(longArrayOf(), longArrayOf(1, 1, 1, 1))
            session.pinInt(0, 6)
            session.beginBindingScope(session.decisionLevel)
            session.tightenObjectiveCutoff(bigIntOf(9))
            session.pinIntAtLeast(decided, 1)

            val conflict = assertIs<PropagationResult.Unsat>(session.pinIntAtLeast(4, 1))

            assertIs<ConflictAnalyzer.AnalysisResult.NotApplicable>(conflict.learnedClause, "decided=$decided")
        }
    }

    @Test
    fun `a model conflict under a binding without the cutoff should still learn`() {
        val factors = listOf(
            Linear(intArrayOf(1, 1), intArrayOf(1, 2), LinearOp.LE, 3),
            Linear(intArrayOf(1, -1), intArrayOf(1, 3), LinearOp.GE, 0),
            Linear(intArrayOf(1, -1), intArrayOf(2, 3), LinearOp.GE, 0),
        )
        val session = PropagationSession(Problem(0, 4, Array(4) { IntDomain(0, 10) }, factors), nativeSat = false)
        session.holdObjectiveCutoff(longArrayOf(), longArrayOf(1, 1, 0, 0))
        session.pinInt(0, 1)
        session.beginBindingScope(session.decisionLevel)
        session.tightenObjectiveCutoff(bigIntOf(100))

        val conflict = assertIs<PropagationResult.Unsat>(session.pinIntAtLeast(3, 2))

        assertIs<ConflictAnalyzer.AnalysisResult.Learned>(conflict.learnedClause)
    }

    @Test
    fun `incremental cutoff activity should restore across backtracks and tighten negative coefficients`() {
        val session = PropagationSession(
            Problem(0, 3, arrayOf(IntDomain(0, 10), IntDomain(0, 10), IntDomain(0, 4)), emptyList()),
            nativeSat = false,
        )
        session.holdObjectiveCutoff(longArrayOf(), longArrayOf(-2, -1, -1))
        session.tightenObjectiveCutoff(bigIntOf(-29))
        assertEquals(8L, session.intDomain(0).min)
        assertEquals(5L, session.intDomain(1).min)
        assertEquals(0L, session.intDomain(2).min)

        assertIs<PropagationResult.Implied>(session.pinIntAtMost(0, 9))
        assertEquals(7L, session.intDomain(1).min)
        assertEquals(1L, session.intDomain(2).min)
        assertIs<PropagationResult.Unsat>(session.pinIntAtMost(1, 6))

        session.popToLevel(0)
        assertEquals(8L, session.intDomain(0).min)
        assertEquals(5L, session.intDomain(1).min)
        assertIs<PropagationResult.Implied>(session.pinIntAtMost(1, 7))
        assertEquals(9L, session.intDomain(0).min)
        assertEquals(2L, session.intDomain(2).min)
    }

    @Test
    fun `a live binding residual should count against the learned memory limit`() {
        val session = PropagationSession(Problem(0, 50, Array(50) { IntDomain(0, 10) }, emptyList()), nativeSat = false)
        session.holdObjectiveCutoff(longArrayOf(), LongArray(50) { 1L })
        session.tightenObjectiveCutoff(bigIntOf(200))
        session.pinInt(0, 6)
        session.beginBindingScope(session.decisionLevel)
        val limit = checkNotNull(session.reclaimLearnedMemory(Long.MAX_VALUE).beforeBytes)
        session.tightenObjectiveCutoff(bigIntOf(200))

        val result = session.reclaimLearnedMemory(limit)

        assertNotEquals(ReclamationStatus.WITHIN_LIMIT, result.status)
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
