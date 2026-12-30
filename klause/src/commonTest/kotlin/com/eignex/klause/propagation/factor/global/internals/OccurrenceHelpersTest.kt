package com.eignex.klause.propagation.factor.global.internals

import com.eignex.klause.intColumns
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Lit
import com.eignex.klause.propagation.excludeIntValues
import com.eignex.klause.propagation.recordingState
import kotlin.test.Test
import kotlin.test.assertEquals

class OccurrenceHelpersTest {
    @Test
    fun `a shared bound explains the whole batch but an independent Hall hole still needs a premise`() {
        val problem = intColumns(IntDomain(0, 64), IntDomain(0, 64), IntDomain(0, 1))
        val state = recordingState(problem, level = 1)
        check(state.tightenIntMin(2, 1))
        val bound = Lit.make(state.atomVarGe(2, 1), false)
        val batch = LongArray(62) { it + 1L }
        for (x in 0..1) {
            check(state.excludeIntValues(x, batch, intArrayOf(bound)))
            check(state.excludeIntValue(x, 63))
        }

        val reason = hallReason(state, intArrayOf(0, 1), IntArray(0))

        val expected = setOf(bound, Lit.make(state.atomVarEq(0, 63), true), Lit.make(state.atomVarEq(1, 63), true))
        assertEquals(expected, reason?.toSet())
    }
}
