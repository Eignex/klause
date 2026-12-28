package com.eignex.klause.factor.table

import com.eignex.klause.factor.PropagationReasonOracle
import com.eignex.klause.factor.PropagationReasonOracle.Outcome
import com.eignex.klause.factor.citedAtoms
import com.eignex.klause.intProblem
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.AtomKind
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.factorAt
import com.eignex.klause.propagation.mark
import com.eignex.klause.propagation.reasonOf
import com.eignex.klause.propagation.recordingState
import com.eignex.klause.propagation.rootPropagatedState
import com.eignex.klause.propagation.undoTo
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class RegularPropagatorTest {

    @Test
    fun `regular cuts should preserve opposite sibling premises after undo`() {
        val regular = Regular(intArrayOf(0, 1), 4, 2, longArrayOf(2, 3, 4, 0, 0, 4, 0, 0), 1, intArrayOf(4))
        val problem = Problem(0, 2, Array(2) { IntDomain(1, 2) }, listOf(regular))
        val state = recordingState(problem)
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
        val problem = intProblem(
            Regular(intArrayOf(0), 1, 2, longArrayOf(1, 1), q0 = 1, accepting = intArrayOf(1)),
            IntDomain(-1000000000000L, 1000000000000L),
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
        val problem = intProblem(
            Regular(
                seq = intArrayOf(0, 1, 2, 3),
                numStates = 2,
                alphabetSize = 2,
                transitions = longArrayOf(2, 1, 0, 1),
                q0 = 1,
                accepting = intArrayOf(1, 2),
            ),
            *Array(4) { IntDomain(1, 2) },
        )
        val state = recordingState(problem, level = 1)
        check(state.tightenIntMax(1, 1L) && state.tightenIntMin(3, 2L))
        state.currentFactor = 0

        check(state.factorAt(0).propagate(state, 0))

        val cited = state.citedAtoms(state.intMinAntecedents[0])
        assertEquals(listOf(Triple(1, AtomKind.LE, 1L)), cited)
    }

    @Test
    fun `interrupted incremental regular filtering should resume and restore sibling reachability`() {
        val transitions = LongArray(6 * 4)
        for (s in 1..4) {
            transitions[s - 1] = (1 + s).toLong()
            transitions[s * 4 + (s - 1)] = 6L
        }
        val regular = Regular(intArrayOf(0, 1), 6, 4, transitions, q0 = 1, accepting = intArrayOf(6))
        val problem = Problem(0, 2, Array(2) { IntDomain(1, 4) }, arrayOf<Factor>(regular))
        val state = rootPropagatedState(problem, resumable = true)
        val root = state.mark()
        state.currentLevel = 1
        check(state.excludeIntValue(0, 2))
        state.beginSeedFixpoint().forEach { }
        state.workLimit = state.work + 4

        assertNull(state.advanceRootFixpoint(ExecutionControl.Never))

        assertTrue(state.rootFixpointPending)
        state.workLimit = Long.MAX_VALUE
        while (state.rootFixpointPending) assertNull(state.advanceRootFixpoint(ExecutionControl.Never))
        assertFalse(2L in state.intDomains[1])
        state.undoTo(root)
        state.currentLevel = 1
        check(state.excludeIntValue(0, 3))
        assertNull(state.runToFixpoint(allFactors = false))
        assertTrue(2L in state.intDomains[1])
        assertFalse(3L in state.intDomains[1])
    }

    @Test
    fun `regular propagation should stop when cancellation triggers during rebuild`() {
        val numStates = 8
        val alphabet = 8
        val transitions = LongArray(numStates * alphabet) { idx ->
            val q = idx / alphabet + 1
            val s = idx % alphabet + 1
            if (q == s) q.toLong() else ((q % numStates) + 1).toLong()
        }
        val regular = Regular(IntArray(16) { it }, numStates, alphabet, transitions, q0 = 1, accepting = intArrayOf(1))
        val problem = Problem(0, 16, Array(16) { IntDomain(1, alphabet.toLong()) }, arrayOf<Factor>(regular))
        val state = PropagationState(problem, Assumptions.None)
        var polls = 0

        assertNull(state.runToFixpoint(allFactors = true, cancellation = ExecutionControl { ++polls >= 2 }))

        assertTrue(state.runCancelled)
        assertTrue(polls >= 2)
    }

    @Test
    fun `interrupted delayed regular reasons should withhold partial premises`() {
        val numStates = 9
        val alphabet = 8
        val transitions = LongArray(numStates * alphabet)
        for (s in 1..alphabet) {
            transitions[s - 1] = (1 + s).toLong()
            transitions[s * alphabet + (s - 1)] = (1 + s).toLong()
        }
        val regular = Regular(
            seq = IntArray(8) { it },
            numStates = numStates,
            alphabetSize = alphabet,
            transitions = transitions,
            q0 = 1,
            accepting = IntArray(alphabet) { it + 2 },
        )
        val problem = Problem(0, 8, Array(8) { IntDomain(1, alphabet.toLong()) }, arrayOf<Factor>(regular))
        val state = rootPropagatedState(problem)
        state.levelToDecisionVar.add(0)
        state.currentLevel = 1
        check(state.tightenIntMax(0, 1))
        assertNull(state.runToFixpoint(allFactors = false))
        val reason = assertNotNull(state.intMaxAntecedents[7])
        var polls = 0
        state.finiteWork.cancellation = ExecutionControl { ++polls >= 2 }

        assertNull(state.reasonOf(reason))

        assertTrue(state.runCancelled)
        assertFalse(state.lazyReasonMemo.containsKey(reason))
    }
}
