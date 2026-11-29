package com.eignex.klause.factor.global

import com.eignex.klause.factor.PropagationReasonOracle
import com.eignex.klause.factor.PropagationReasonOracle.Outcome
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.intdomain.intDomainFromSurvivors
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.PropagationSession
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs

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
}
