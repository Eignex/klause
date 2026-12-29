package com.eignex.klause.solver.search

import kotlin.random.Random
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNull

class VsidsTest {
    @Test
    fun `a restart should leave an abandoned untiered pick for refill`() {
        val open = booleanArrayOf(true, true)
        val state = object : BranchingState {
            override val numBoolVars: Int = open.size
            override val numIntVars: Int = 0
            override fun needsBoolDecision(variable: Int): Boolean = open[variable]
            override fun needsIntDecision(variable: Int): Boolean = false
        }
        val rng = Random(0)
        val vsids = Vsids()
        assertEquals(VarRef.Bool(0), vsids.pick(state, rng))
        open[0] = false
        vsids.onConflict(VarRef.Bool(1), BranchingConflict.Empty)
        assertEquals(VarRef.Bool(1), vsids.pick(state, rng))

        open[0] = true
        vsids.onUnassign(VarRef.Bool(0))
        vsids.onRestart()

        assertEquals(VarRef.Bool(0), vsids.pick(state, rng))
        open[0] = false
        assertEquals(VarRef.Bool(1), vsids.pick(state, rng))
        open[1] = false
        assertNull(vsids.pick(state, rng))
    }

    @Test
    fun `a restart should keep an uncommitted primary ahead of secondary atoms`() {
        val state = object : BranchingState {
            override val numBoolVars: Int = 2
            override val numIntVars: Int = 0
            override fun needsBoolDecision(variable: Int): Boolean = true
            override fun needsIntDecision(variable: Int): Boolean = false
        }
        val rng = Random(0)
        val vsids = Vsids.tiered(priorityBoolCutoff = 1)
        assertEquals(VarRef.Bool(0), vsids.pick(state, rng))
        vsids.onConflict(VarRef.Bool(1), BranchingConflict.Empty)

        vsids.onRestart()

        assertEquals(VarRef.Bool(0), vsids.pick(state, rng))
    }
}
