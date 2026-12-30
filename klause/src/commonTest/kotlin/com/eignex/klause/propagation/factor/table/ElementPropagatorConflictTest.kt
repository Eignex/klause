package com.eignex.klause.propagation.factor.table

import com.eignex.klause.factor.table.Element
import com.eignex.klause.intProblem
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Lit
import com.eignex.klause.propagation.factorAt
import com.eignex.klause.propagation.recordingState
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals

class ElementPropagatorConflictTest {
    @Test
    fun `one result bound covers constants behind carved index holes`() {
        val problem = intProblem(
            Element(0, 1, LongArray(64) { it.toLong() }, false, 1),
            IntDomain(1, 64), IntDomain(0, 99),
        )
        val state = recordingState(problem, level = 1)
        for (i in 2L..63L) check(state.excludeIntValue(0, i))
        check(state.tightenIntMin(1, 64))

        val reason = state.factorAt(0).conflictReason(state, 0)

        assertContentEquals(intArrayOf(Lit.make(state.atomVarGe(1, 64), false)), reason)
    }

    @Test
    fun `a missing repeated constant covers its positions but keeps the remaining index hole`() {
        val problem = intProblem(
            Element(0, 1, longArrayOf(2, 2, 3, 2, 2), false, 0),
            IntDomain(0, 4), IntDomain(1, 4),
        )
        val state = recordingState(problem, level = 1)
        for (i in 1L..3L) check(state.excludeIntValue(0, i))
        check(state.excludeIntValue(1, 2))

        val reason = state.factorAt(0).conflictReason(state, 0)

        val expected = setOf(Lit.make(state.atomVarEq(1, 2), true), Lit.make(state.atomVarEq(0, 2), true))
        assertEquals(expected, reason?.toSet())
    }
}
