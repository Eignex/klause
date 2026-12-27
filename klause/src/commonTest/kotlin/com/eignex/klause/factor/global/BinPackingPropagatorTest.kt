package com.eignex.klause.factor.global

import com.eignex.klause.factor.PropagationReasonOracle
import com.eignex.klause.factor.PropagationReasonOracle.Outcome
import com.eignex.klause.intProblem
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Lit
import com.eignex.klause.propagation.IntEvent
import com.eignex.klause.propagation.factorAt
import com.eignex.klause.propagation.reasonOf
import com.eignex.klause.propagation.recordingState
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class BinPackingPropagatorTest {

    @Test
    fun `bin packing should subscribe only to fixed events`() {
        val problem = intProblem(
            BinPacking(intArrayOf(0, 1, 2), longArrayOf(3L, 4L, 5L), capacity = 6L),
            IntDomain(0, 2),
            IntDomain(0, 2),
            IntDomain(0, 2),
        )
        val watches = assertNotNull(problem.propagators[0].initialIntEventWatches)

        assertEquals(3, watches.size)
        for (packed in watches) assertEquals(IntEvent.FIXED, IntEvent.kindOf(packed))
    }

    @Test
    fun `bin packing exclusion reason should cite only items fixed to the overloaded bin`() {
        val problem = intProblem(
            BinPacking(intArrayOf(0, 1, 2, 3), longArrayOf(4L, 2L, 3L, 3L), capacity = 6L),
            IntDomain(0, 2),
            IntDomain(0, 2),
            IntDomain(0, 2),
            IntDomain(0, 2),
        )
        val state = recordingState(problem, level = 1)
        check(state.setInt(0, 0) && state.setInt(1, 1))
        state.currentFactor = 0

        assertTrue(state.factorAt(0).propagate(state, 0))
        assertFalse(0L in state.intDomains[2])
        assertTrue(1L in state.intDomains[2])
        val reason = assertNotNull(state.reasonOf(state.intMinAntecedents[2]))
        val citedVars = reason.map { state.atoms.intVar[Lit.variable(it)] }.toSet()
        assertEquals(setOf(0), citedVars)
    }

    @Test
    fun `bin packing deductions and overload conflicts should be implied by their reasons`() {
        val problem = intProblem(
            BinPacking(intArrayOf(0, 1, 2, 3), longArrayOf(4L, 3L, 4L, 2L), capacity = 6L),
            IntDomain(0, 2),
            IntDomain(0, 2),
            IntDomain(0, 2),
            IntDomain(0, 2),
        )

        assertEquals(
            Outcome.DEDUCTION,
            PropagationReasonOracle.assertReasonsImply(problem, "bin-packing-deduction") { state ->
                state.setInt(0, 0) && state.setInt(3, 1)
            },
        )
        assertEquals(
            Outcome.CONFLICT,
            PropagationReasonOracle.assertReasonsImply(problem, "bin-packing-conflict") { state ->
                state.setInt(0, 0) && state.setInt(1, 0) && state.setInt(3, 1)
            },
        )
    }
}
