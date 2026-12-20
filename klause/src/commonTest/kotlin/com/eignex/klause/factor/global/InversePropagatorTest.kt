package com.eignex.klause.factor.global

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.factor.PropagationReasonOracle
import com.eignex.klause.factor.PropagationReasonOracle.Outcome
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.Assumptions
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.bake
import com.eignex.klause.propagation.factorAt
import com.eignex.klause.propagation.holeReasonFor
import com.eignex.klause.propagation.mark
import com.eignex.klause.propagation.propagate
import com.eignex.klause.propagation.reasonOf
import com.eignex.klause.propagation.undoTo
import com.eignex.klause.solver.SolveResult
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class InversePropagatorTest {

    @Test
    fun `a mirrored root Hall deletion should need no trail explanation`() {
        val full = IntDomain(0, 3)
        val hall = IntDomain(0, 2).excludeValue(1)
        val other = IntDomain(1, 2)
        val problem = Problem(
            numBoolVars = 0,
            numIntVars = 8,
            intDomains = arrayOf(hall, full, full, hall, full, other, full, other),
            factors = arrayOf<Factor>(Inverse(intArrayOf(0, 1, 2, 3), intArrayOf(4, 5, 6, 7))),
        )
        val state = PropagationState(problem, Assumptions.None)

        assertNull(state.runToFixpoint(allFactors = true))

        assertFalse(1L in state.intDomains[6])
        assertNull(state.holeReasonFor(6, 1))
    }

    @Test
    fun `a mirrored Hall deletion should share the forward explanation`() {
        val problem = Problem(
            numBoolVars = 0,
            numIntVars = 8,
            intDomains = Array(8) { IntDomain(0, 3) },
            factors = arrayOf<Factor>(Inverse(intArrayOf(0, 1, 2, 3), intArrayOf(4, 5, 6, 7))),
        )
        val state = PropagationState(problem, Assumptions.None)
        assertNull(state.runToFixpoint(allFactors = true))
        state.undoLogging = true
        state.levelToDecisionVar.add(0)
        state.currentLevel = 1
        for (v in intArrayOf(0, 3)) {
            check(state.excludeIntValue(v, 1) && state.excludeIntValue(v, 3))
        }

        assertNull(state.runToFixpoint(allFactors = false))

        val forward = assertNotNull(state.reasonOf(state.holeReasonFor(1, 2)))
        val backward = assertNotNull(state.reasonOf(state.holeReasonFor(6, 1)))
        assertContentEquals(forward, backward)
    }

    @Test
    fun `a restored sibling should mirror only its own Hall deletions`() {
        val problem = Problem(
            numBoolVars = 0,
            numIntVars = 8,
            intDomains = Array(8) { IntDomain(0, 3) },
            factors = arrayOf<Factor>(Inverse(intArrayOf(0, 1, 2, 3), intArrayOf(4, 5, 6, 7))),
        )
        val state = PropagationState(problem, Assumptions.None)
        assertNull(state.runToFixpoint(allFactors = true))
        state.undoLogging = true
        val root = state.mark()
        state.levelToDecisionVar.add(0)
        state.currentLevel = 1
        for (v in intArrayOf(0, 3)) {
            check(state.excludeIntValue(v, 1) && state.excludeIntValue(v, 3))
        }
        assertNull(state.runToFixpoint(allFactors = false))
        check(1L !in state.intDomains[6])
        state.undoTo(root)
        state.levelToDecisionVar.add(0)
        state.currentLevel = 1
        for (v in intArrayOf(0, 3)) {
            check(state.excludeIntValue(v, 0) && state.excludeIntValue(v, 2))
        }

        assertNull(state.runToFixpoint(allFactors = false))

        assertTrue(1L in state.intDomains[6])
        assertFalse(1L in state.intDomains[7])
    }

    @Test
    fun `inverse should preserve channel values beyond the largest int offset`() {
        val offset = Int.MAX_VALUE.toLong()
        val problem = Problem(
            numBoolVars = 0,
            numIntVars = 4,
            intDomains = arrayOf(
                IntDomain(offset + 1, offset + 1), IntDomain(offset, offset),
                IntDomain(offset, offset + 1), IntDomain(offset, offset + 1),
            ),
            factors = arrayOf<Factor>(
                Inverse(intArrayOf(0, 1), intArrayOf(2, 3), Int.MAX_VALUE, Int.MAX_VALUE),
            ),
        )

        val state = PropagationState(problem, Assumptions.None)
        state.currentFactor = 0

        assertTrue(state.factorAt(0).propagate(state, 0))

        assertEquals(offset + 1, state.intDomains[2].min)
        assertEquals(offset + 1, state.intDomains[2].max)
        assertEquals(offset, state.intDomains[3].min)
        assertEquals(offset, state.intDomains[3].max)
    }

    @Test
    fun `inverse deductions should be implied by their reasons under carved holes`() {
        val n = 3
        val problem = Problem(
            numBoolVars = 0,
            numIntVars = 2 * n,
            intDomains = Array(2 * n) { IntDomain(0, n - 1L) },
            factors = arrayOf<Factor>(Inverse(f = IntArray(n) { it }, g = IntArray(n) { n + it })),
        )
        assertEquals(
            Outcome.DEDUCTION,
            PropagationReasonOracle.assertReasonsImply(problem, "inverse-deduction") { state ->
                state.excludeIntValue(0, 0) && state.excludeIntValue(0, 2)
            },
        )
        assertEquals(
            Outcome.CONFLICT,
            PropagationReasonOracle.assertReasonsImply(problem, "inverse-conflict") { state ->
                state.excludeIntValue(0, 0) && state.excludeIntValue(0, 2) && state.excludeIntValue(4, 0)
            },
        )
    }

    @Test
    fun `singleton on one side should force the other`() {
        val problem = Problem(
            numBoolVars = 0,
            numIntVars = 6,
            intDomains = arrayOf(
                IntDomain(2, 2),
                IntDomain(0, 2),
                IntDomain(0, 2),
                IntDomain(0, 2),
                IntDomain(0, 2),
                IntDomain(0, 2),
            ),
            factors = arrayOf<Factor>(Inverse(f = intArrayOf(0, 1, 2), g = intArrayOf(3, 4, 5))),
        )
        val r = BacktrackSolver(problem.bake()).solve(BacktrackParams(randomSeed = 0L))
        val sat = assertIs<SolveResult.Sat>(r)
        assertEquals(0, sat.assignment.ints[5])
    }

    @Test
    fun `a removed value should cascade to the mirrored side`() {
        val problem = Problem(
            numBoolVars = 0,
            numIntVars = 4,
            intDomains = arrayOf(IntDomain(0, 1), IntDomain(0, 1), IntDomain(1, 1), IntDomain(0, 1)),
            factors = arrayOf<Factor>(Inverse(f = intArrayOf(0, 1), g = intArrayOf(2, 3))),
        )
        val impl = assertIs<PropagationResult.Implied>(problem.propagate(Assumptions.None))
        assertEquals(1, impl.intValueOrNull(0))
        assertEquals(0, impl.intValueOrNull(3))
    }
}
