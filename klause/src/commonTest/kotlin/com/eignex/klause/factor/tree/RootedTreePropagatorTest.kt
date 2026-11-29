package com.eignex.klause.factor.tree

import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.Assumptions
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.mark
import com.eignex.klause.propagation.pinBoolAsDecision
import com.eignex.klause.propagation.reasonOf
import com.eignex.klause.propagation.undoTo
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNull
import kotlin.test.assertTrue

class RootedTreePropagatorTest {
    @Test
    fun `a required bridge should cite the disconnected alternative and retract with it`() {
        val state = PropagationState(triangle(IntDomain(1, 1)), Assumptions.None)
        assertNull(state.runToFixpoint(allFactors = true))
        state.undoLogging = true
        val mark = state.mark()
        check(state.pinBoolAsDecision(2, true) && state.pinBoolAsDecision(5, false))

        assertNull(state.runToFixpoint(allFactors = false))

        assertEquals(true, state.boolValues[3])
        assertEquals(
            setOf(Lit.make(0, false), Lit.make(2, false), Lit.make(5, true)),
            state.reasonOf(state.boolAntecedents[3])?.toSet(),
        )
        state.undoTo(mark)
        assertNull(state.boolValues[3])
    }

    @Test
    fun `a bridge reason should exclude a vertex pinned after the deduction`() {
        val state = PropagationState(triangle(IntDomain(1, 1)), Assumptions.None)
        assertNull(state.runToFixpoint(allFactors = true))
        state.undoLogging = true
        check(state.pinBoolAsDecision(1, true) && state.pinBoolAsDecision(4, false))
        assertNull(state.runToFixpoint(allFactors = false))
        assertEquals(true, state.boolValues[3])
        check(state.pinBoolAsDecision(2, false))
        assertNull(state.runToFixpoint(allFactors = false))

        val reason = state.reasonOf(state.boolAntecedents[3])

        assertEquals(setOf(Lit.make(0, false), Lit.make(1, false), Lit.make(4, true)), reason?.toSet())
    }

    @Test
    fun `an excluded root vertex should remove an interior root value`() {
        val state = PropagationState(triangle(IntDomain(1, 3)), Assumptions(bools = mapOf(1 to false)))

        assertNull(state.runToFixpoint(allFactors = true))

        val root = state.intDomains[0]
        assertTrue(1L in root && 2L !in root && 3L in root)
    }

    @Test
    fun `a closing edge should cite the selected path`() {
        val state = PropagationState(triangle(IntDomain(1, 1)), Assumptions.None)
        state.undoLogging = true
        check(state.pinBoolAsDecision(3, true) && state.pinBoolAsDecision(4, true))

        assertNull(state.runToFixpoint(allFactors = true))

        assertEquals(false, state.boolValues[5])
        assertEquals(
            setOf(Lit.make(3, false), Lit.make(4, false)),
            state.reasonOf(state.boolAntecedents[5])?.toSet(),
        )
    }

    private fun triangle(root: IntDomain): Problem = Problem(
        numBoolVars = 6,
        numIntVars = 1,
        intDomains = arrayOf(root),
        factors = arrayOf(
            RootedTree(
                from = intArrayOf(0, 1, 0),
                to = intArrayOf(1, 2, 2),
                root = 0,
                nodes = IntArray(3) { Lit.make(it, true) },
                edges = IntArray(3) { Lit.make(it + 3, true) },
            ),
        ),
    )
}
