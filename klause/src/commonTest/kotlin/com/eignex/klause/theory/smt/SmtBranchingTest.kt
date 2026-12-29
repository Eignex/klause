package com.eignex.klause.theory.smt

import com.eignex.klause.solver.search.BranchingState
import com.eignex.klause.solver.search.HeuristicBooleanBranching
import com.eignex.klause.solver.search.TRAIL_DENSE_BOOL_LIMIT
import com.eignex.klause.solver.search.VarRef
import kotlin.random.Random
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNull

class SmtBranchingTest {
    @Test
    fun `retracted atoms should become eligible after dense activity growth`() {
        val sparse = TRAIL_DENSE_BOOL_LIMIT
        var free = -1
        val state = object : BranchingState {
            override val numBoolVars = sparse + 1
            override val numIntVars = 0
            override fun needsBoolDecision(variable: Int): Boolean = variable == free
            override fun needsIntDecision(variable: Int): Boolean = false
        }
        val focus = SmtBranching()
        val branching = HeuristicBooleanBranching(focus, 0)
        val rng = Random(0)
        focus.requireLiteral(0)
        focus.requireLiteral(sparse shl 1)
        focus.requireLiteral(1024 shl 1)
        for (variable in intArrayOf(sparse, 0)) {
            free = -1
            assertNull(focus.pick(state, rng))

            free = variable
            branching.onUnassign(variable)

            assertEquals(VarRef.Bool(variable), focus.pick(state, rng))
        }
    }
}
