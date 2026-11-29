package com.eignex.klause.factor.global

import com.eignex.klause.factor.PropagationReasonOracle
import com.eignex.klause.factor.PropagationReasonOracle.Outcome
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.intdomain.intDomainFromSurvivors
import com.eignex.klause.propagation.Assumptions
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.setIntMinAsDecision
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNull

class SingleValueCountPropagatorTest {
    @Test
    fun `a repeated input cannot consume more than the fixed upper bound`() {
        val sparse = intDomainFromSurvivors(longArrayOf(0, 2, 4))
        val factor = GlobalCardinality(
            intArrayOf(0, 0, 1), longArrayOf(2), countLow = intArrayOf(0), countHigh = intArrayOf(1),
        )
        val session = PropagationSession(Problem(0, 2, arrayOf(sparse, sparse), arrayOf(factor)))

        assertIs<PropagationResult.Implied>(session.pinIntAtMost(1, 4))

        assertEquals(intDomainFromSurvivors(longArrayOf(0, 4)), session.intDomain(0))
    }

    @Test
    fun `a sibling restores the count before rounding across a count hole`() {
        val countDomain = intDomainFromSurvivors(longArrayOf(0, 2))
        val factor = GlobalCardinality(intArrayOf(0, 1), longArrayOf(1), countVars = intArrayOf(2))
        val session = PropagationSession(
            Problem(0, 3, arrayOf(IntDomain(0, 1), IntDomain(0, 1), countDomain), arrayOf(factor)),
        )
        assertIs<PropagationResult.Implied>(session.pinIntAtLeast(0, 1))

        session.popToLevel(0)
        assertIs<PropagationResult.Implied>(session.pinIntAtMost(0, 0))

        assertEquals(IntDomain(0, 0), session.intDomain(1))
        assertEquals(IntDomain(0, 0), session.intDomain(2))
    }

    @Test
    fun `a weighted deduction cites the exclusion that reduced the possible count`() {
        val factor = GlobalCardinality(intArrayOf(0, 0, 1, 2), longArrayOf(1), countVars = intArrayOf(3))
        val problem = Problem(
            0, 4, arrayOf(IntDomain(0, 2), IntDomain(0, 2), IntDomain(0, 2), IntDomain(2, 3)), arrayOf(factor),
        )

        val outcome = PropagationReasonOracle.assertReasonsImply(problem, "weighted count") { state ->
            state.excludeIntValue(1, 1)
        }

        assertEquals(Outcome.DEDUCTION, outcome)
    }

    @Test
    fun `successive finite grants should finish initializing a wide count`() {
        val size = 192
        val factor = GlobalCardinality(
            IntArray(size) { it }, longArrayOf(1), countLow = intArrayOf(0), countHigh = intArrayOf(1),
        )
        val domains = Array(size) { IntDomain(if (it == 0) 1 else 0, 1) }
        val state = PropagationState(Problem(0, size, domains, arrayOf(factor)), Assumptions.None)
        state.beginRootFixpoint().forEach { }

        finishAcrossFiniteGrants(state)

        assertEquals(IntDomain(0, 0), state.intDomains[size - 1])
    }

    @Test
    fun `successive finite grants should finish a saturated count with a branch reason`() {
        val size = 192
        val factor = GlobalCardinality(
            IntArray(size) { it }, longArrayOf(1), countLow = intArrayOf(0), countHigh = intArrayOf(1),
        )
        val problem = Problem(0, size, Array(size) { IntDomain(0, 1) }, arrayOf(factor))
        val state = PropagationState(problem, Assumptions.None)
        state.beginRootFixpoint().forEach { }
        while (state.rootFixpointPending) check(state.advanceRootFixpoint(ExecutionControl.Never) == null)
        state.undoLogging = true
        state.currentLevel = 1
        check(state.setIntMinAsDecision(0, 1))
        state.beginSeedFixpoint().forEach { }

        finishAcrossFiniteGrants(state)

        assertEquals(IntDomain(0, 0), state.intDomains[size - 1])
    }

    @Test
    fun `a forced input should publish all bound atoms within finite grants`() {
        val value = 192L
        val factor = GlobalCardinality(
            intArrayOf(0), longArrayOf(value), countLow = intArrayOf(1), countHigh = intArrayOf(1),
        )
        val state = PropagationState(Problem(0, 1, arrayOf(IntDomain(0, value)), arrayOf(factor)), Assumptions.None)
        for (threshold in 1L..value) state.atomVarGe(0, threshold)
        state.beginRootFixpoint().forEach { }

        finishAcrossFiniteGrants(state)

        assertEquals(IntDomain(value, value), state.intDomains[0])
    }

    private fun finishAcrossFiniteGrants(state: PropagationState) {
        repeat(32) {
            if (!state.rootFixpointPending) return
            val start = state.work
            assertNull(state.advanceRootFixpoint(ExecutionControl { state.work - start >= 64L }))
        }
        assertFalse(state.rootFixpointPending)
    }
}
