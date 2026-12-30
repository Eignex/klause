package com.eignex.klause.bound

import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertTrue

class LinearObjectiveBoundTest {

    @Test
    fun `integer box bounds compare exact fractional cutoffs`() {
        val problem = Problem(0, 1, arrayOf(IntDomain(3, 5)), emptyArray())
        val session = PropagationSession(problem)
        val objective = LinearObjective(intCoefficients = longArrayOf(1))
        val half = BigFraction.ofLong(2).reciprocal()

        for ((cutoff, expected) in listOf(
            BigFraction.ofLong(5) * half to true,
            BigFraction.ofLong(3) to true,
            BigFraction.ofLong(7) * half to false,
        )) {
            assertEquals(expected, linearBoundDominates(objective, session, cutoff))
        }
    }

    @Test
    fun `the smallest integer box bound retains exact dominance`() {
        val problem = Problem(0, 1, arrayOf(IntDomain(1, 1)), emptyArray())
        val session = PropagationSession(problem)
        val objective = LinearObjective(intCoefficients = longArrayOf(Long.MIN_VALUE))

        val dominated = linearBoundDominates(objective, session, BigFraction.ofLong(Long.MIN_VALUE))

        assertTrue(dominated)
    }

    @Test
    fun `overflowing integer box bounds retain exact dominance`() {
        val problem = Problem(0, 2, Array(2) { IntDomain(1, 1) }, emptyArray())
        val session = PropagationSession(problem)
        val objective = LinearObjective(intCoefficients = LongArray(2) { Long.MAX_VALUE })
        val lower = BigFraction.ofLong(Long.MAX_VALUE) * BigFraction.ofLong(2)

        for ((cutoff, expected) in listOf(lower to true, lower + BigFraction.ONE to false)) {
            assertEquals(expected, linearBoundDominates(objective, session, cutoff))
        }
    }

    @Test
    fun `exact boolean box dominance survives cached contribution overflow`() {
        val problem = Problem(2, 0, emptyArray(), emptyArray())
        val session = PropagationSession(problem)
        val objective = LinearObjective(boolWeights = LongArray(2) { Long.MAX_VALUE })

        linearLowerBound(objective, session)
        session.pinBool(0, true)
        session.pinBool(1, true)
        val dominated = linearBoundDominates(objective, session, BigFraction.ONE)

        assertTrue(dominated)
    }

    @Test
    fun `exact boolean box dominance follows a backtrack`() {
        val problem = Problem(2, 0, emptyArray(), emptyArray())
        val session = PropagationSession(problem)
        val objective = LinearObjective(boolWeights = longArrayOf(5, -2))

        assertFalse(linearBoundDominates(objective, session, BigFraction.ZERO))
        session.pinBool(0, true)
        assertTrue(linearBoundDominates(objective, session, BigFraction.ZERO))

        session.popToLevel(0)

        assertFalse(linearBoundDominates(objective, session, BigFraction.ZERO))
    }
}
