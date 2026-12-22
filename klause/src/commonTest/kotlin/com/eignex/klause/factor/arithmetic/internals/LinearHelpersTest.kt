package com.eignex.klause.factor.arithmetic.internals

import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.Assumptions
import com.eignex.klause.propagation.PropagationState
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertTrue

class LinearHelpersTest {
    @Test
    fun `successive reasons should deduplicate holes and keep their own ordered premises`() {
        val problem = Problem(1, 2, Array(2) { IntDomain(0, 5) }, emptyArray())
        val state = PropagationState(problem, Assumptions.None)
        assertTrue(state.excludeIntValue(0, 2))
        assertTrue(state.tightenIntMin(1, 1))
        val guard = Lit.make(0, true)
        val first = collectHoleAndBoundAntecedents(state, intArrayOf(0, 0, 1), guard, includeExtraLit = true)

        val second = collectHoleAndBoundAntecedents(state, intArrayOf(1, 0))

        val hole = Lit.make(state.atomVarEq(0, 2), true)
        val lower = Lit.make(state.atomVarGe(1, 1), false)
        assertContentEquals(intArrayOf(guard, hole, lower), first)
        assertContentEquals(intArrayOf(lower, hole), second)
    }
}
