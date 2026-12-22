package com.eignex.klause.factor.table

import com.eignex.klause.factor.PropagationReasonOracle
import com.eignex.klause.factor.PropagationReasonOracle.Outcome
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.Assumptions
import com.eignex.klause.propagation.AtomKind
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.factorAt
import com.eignex.klause.propagation.mark
import com.eignex.klause.propagation.reasonOf
import com.eignex.klause.propagation.undoTo
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue

class RegularPropagatorTest {

    @Test
    fun `regular cuts should preserve opposite sibling premises after undo`() {
        val regular = Regular(intArrayOf(0, 1), 4, 2, longArrayOf(2, 3, 4, 0, 0, 4, 0, 0), 1, intArrayOf(4))
        val problem = Problem(0, 2, Array(2) { IntDomain(1, 2) }, listOf(regular))
        val state = PropagationState(problem, Assumptions.None)
        state.undoLogging = true
        val root = state.mark()
        state.currentLevel = 1
        check(state.tightenIntMax(0, 1))
        val factor = state.factorAt(0)
        val left = checkNotNull(factor.explain(state, 0, intArrayOf(1), state.undo.size, 1))

        state.undoTo(root)
        state.currentLevel = 1
        check(state.tightenIntMin(1, 2))
        val right = checkNotNull(factor.explain(state, 0, intArrayOf(0), state.undo.size, 1))

        assertEquals(listOf(0), left.map { state.atoms.intVar[Lit.variable(it)] })
        assertEquals(listOf(1), right.map { state.atoms.intVar[Lit.variable(it)] })
    }

    @Test
    fun `regular restricts wide sequence domains to its alphabet`() {
        val problem = Problem(
            numBoolVars = 0,
            numIntVars = 1,
            intDomains = arrayOf(IntDomain(-1000000000000L, 1000000000000L)),
            factors = arrayOf<Factor>(
                Regular(intArrayOf(0), 1, 2, longArrayOf(1, 1), q0 = 1, accepting = intArrayOf(1)),
            ),
        )
        val state = PropagationState(problem, Assumptions.None)
        state.currentFactor = 0

        assertTrue(state.factorAt(0).propagate(state, 0))

        assertEquals(1L, state.intDomains[0].min)
        assertEquals(2L, state.intDomains[0].max)
    }

    @Test
    fun `regular deductions should be implied by their reasons under carved holes`() {
        val transitions = longArrayOf(2, 1, 3, 0, 3, 2, 3, 0, 3)
        val regular = Regular(IntArray(4) { it }, 3, 3, transitions, q0 = 1, accepting = intArrayOf(3))
        val problem = Problem(0, 4, Array(4) { IntDomain(1, 3) }, listOf(regular))
        val d = PropagationReasonOracle.assertReasonsImply(problem, "regular-deduction") { state ->
            state.excludeIntValue(0, 2) && state.tightenIntMax(1, 1) && state.tightenIntMin(3, 2)
        }
        assertEquals(Outcome.DEDUCTION, d)
        val c = PropagationReasonOracle.assertReasonsImply(problem, "regular-conflict") { state ->
            state.excludeIntValue(0, 2) && state.tightenIntMax(1, 1) &&
                state.tightenIntMax(3, 2) && state.excludeIntValue(3, 1)
        }
        assertEquals(Outcome.CONFLICT, c)
    }

    @Test
    fun `a regular prune should cite only the symbols its cut of the automaton crosses`() {
        val problem = Problem(
            numBoolVars = 0,
            numIntVars = 4,
            intDomains = Array(4) { IntDomain(1, 2) },
            factors = arrayOf<Factor>(
                Regular(
                    seq = intArrayOf(0, 1, 2, 3),
                    numStates = 2,
                    alphabetSize = 2,
                    transitions = longArrayOf(2, 1, 0, 1),
                    q0 = 1,
                    accepting = intArrayOf(1, 2),
                ),
            ),
        )
        val state = PropagationState(problem, Assumptions.None)
        state.undoLogging = true
        state.currentLevel = 1
        check(state.tightenIntMax(1, 1L) && state.tightenIntMin(3, 2L))
        state.currentFactor = 0

        check(state.factorAt(0).propagate(state, 0))

        val cited = state.reasonOf(state.intMinAntecedents[0])!!.map { lit ->
            val atom = Lit.variable(lit) - problem.numBoolVars
            Triple(state.atoms.intVar[atom], state.atoms.kind[atom], state.atoms.threshold[atom])
        }
        assertEquals(listOf(Triple(1, AtomKind.LE, 1L)), cited)
    }
}
