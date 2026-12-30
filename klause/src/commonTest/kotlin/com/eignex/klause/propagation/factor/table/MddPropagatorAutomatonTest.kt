package com.eignex.klause.propagation.factor.table

import com.eignex.klause.factor.PropagationReasonOracle
import com.eignex.klause.factor.PropagationReasonOracle.Outcome
import com.eignex.klause.factor.citedAtoms
import com.eignex.klause.intProblem
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.lowering.Automaton
import com.eignex.klause.propagation.AtomKind
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.factor.table.internals.MddIncrementalState
import com.eignex.klause.propagation.factorAt
import com.eignex.klause.propagation.mark
import com.eignex.klause.propagation.recordingState
import com.eignex.klause.propagation.undoTo
import com.eignex.klause.solution.Assumptions
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertTrue

class MddPropagatorAutomatonTest {

    @Test
    fun `automaton cuts should preserve opposite sibling premises after undo`() {
        val automaton = Automaton.ofTable(4, 2, longArrayOf(2, 3, 4, 0, 0, 4, 0, 0), 1, intArrayOf(4))
        val problem = Problem(0, 2, Array(2) { IntDomain(1, 2) }, listOf(automaton.toMdd(intArrayOf(0, 1))))
        val state = recordingState(problem)
        val root = state.mark()
        state.currentLevel = 1
        check(state.tightenIntMax(0, 1))
        val factor = state.factorAt(0)
        val left = checkNotNull(factor.explain(state, 0, prune(1), state.undo.size, 1))

        state.undoTo(root)
        state.currentLevel = 1
        check(state.tightenIntMin(1, 2))
        val right = checkNotNull(factor.explain(state, 0, prune(0), state.undo.size, 1))

        assertEquals(listOf(0), left.map { state.atoms.intVar[Lit.variable(it)] })
        assertEquals(listOf(1), right.map { state.atoms.intVar[Lit.variable(it)] })
    }

    @Test
    fun `an automaton should restrict wide sequence domains to its alphabet`() {
        val problem = intProblem(
            Automaton.ofTable(1, 2, longArrayOf(1, 1), 1, intArrayOf(1)).toMdd(intArrayOf(0)),
            IntDomain(-1000000000000L, 1000000000000L),
        )
        val state = PropagationState(problem, Assumptions.None)
        state.currentFactor = 0

        assertTrue(state.factorAt(0).propagate(state, 0))

        assertEquals(1L, state.intDomains[0].min)
        assertEquals(2L, state.intDomains[0].max)
    }

    @Test
    fun `automaton deductions should be implied by their reasons under carved holes`() {
        val transitions = longArrayOf(2, 1, 3, 0, 3, 2, 3, 0, 3)
        val diagram = Automaton.ofTable(3, 3, transitions, 1, intArrayOf(3)).toMdd(IntArray(4) { it })
        val problem = Problem(0, 4, Array(4) { IntDomain(1, 3) }, listOf(diagram))
        val d = PropagationReasonOracle.assertReasonsImply(problem, "automaton-deduction") { state ->
            state.excludeIntValue(0, 2) && state.tightenIntMax(1, 1) && state.tightenIntMin(3, 2)
        }
        assertEquals(Outcome.DEDUCTION, d)
        val c = PropagationReasonOracle.assertReasonsImply(problem, "automaton-conflict") { state ->
            state.excludeIntValue(0, 2) && state.tightenIntMax(1, 1) &&
                state.tightenIntMax(3, 2) && state.excludeIntValue(3, 1)
        }
        assertEquals(Outcome.CONFLICT, c)
    }

    @Test
    fun `an automaton prune should cite only the symbols its cut of the automaton crosses`() {
        val problem = intProblem(
            Automaton.ofTable(2, 2, longArrayOf(2, 1, 0, 1), 1, intArrayOf(1, 2)).toMdd(intArrayOf(0, 1, 2, 3)),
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
    fun `sibling branches should restore the reachability of both shared layers`() {
        val automaton = Automaton(4, longArrayOf(0, -2, 1, 0, 5, 2, 1, 5, 3, 2, -2, 3), 0, intArrayOf(3))
        val problem = Problem(0, 2, Array(2) { IntDomain(-2, 5) }, listOf(automaton.toMdd(intArrayOf(0, 1))))
        val session = PropagationSession(problem)
        assertIs<PropagationResult.Implied>(session.pinInt(0, -2))
        assertEquals(IntDomain(5, 5), session.intDomain(1))

        session.popToLevel(0)
        assertIs<PropagationResult.Implied>(session.pinInt(1, -2))

        assertEquals(IntDomain(5, 5), session.intDomain(0))
    }

    private fun prune(position: Int): IntArray = intArrayOf(MddIncrementalState.PRUNE, position)
}
