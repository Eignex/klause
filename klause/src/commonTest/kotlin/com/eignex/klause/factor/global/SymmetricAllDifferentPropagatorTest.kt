package com.eignex.klause.factor.global

import com.eignex.klause.factor.PropagationReasonOracle
import com.eignex.klause.factor.PropagationReasonOracle.Outcome
import com.eignex.klause.intProblem
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.propagate
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs

class SymmetricAllDifferentPropagatorTest {

    @Test
    fun `root propagation should force a mirror beyond the largest int`() {
        val offset = Int.MAX_VALUE.toLong()
        val problem = intProblem(
            SymmetricAllDifferent(intArrayOf(0, 1), Int.MAX_VALUE),
            IntDomain(offset, offset + 1), IntDomain(offset, offset),
        )

        val implied = assertIs<PropagationResult.Implied>(problem.propagate())

        assertEquals(offset + 1, implied.intValueOrNull(0))
    }

    @Test
    fun `root propagation should reject a nonreciprocal mirror at the largest int offset`() {
        val offset = Int.MAX_VALUE.toLong()
        val problem = intProblem(
            SymmetricAllDifferent(intArrayOf(0, 1, 2), Int.MAX_VALUE),
            IntDomain(offset + 1, offset + 1), IntDomain(offset + 2, offset + 2), IntDomain(offset, offset + 2),
        )

        assertIs<PropagationResult.Unsat>(problem.propagate())
    }

    @Test
    fun `symmetric alldifferent reasons should cover mirror deductions and conflicts`() {
        val problem = intProblem(SymmetricAllDifferent(IntArray(5) { it }), *Array(5) { IntDomain(0, 4) })
        for ((mismatch, expected) in listOf(false to Outcome.DEDUCTION, true to Outcome.CONFLICT)) {
            val outcome = PropagationReasonOracle.assertReasonsImply(problem, "mismatch=$mismatch") { state ->
                state.setInt(1, 3) && (!mismatch || state.setInt(3, 0))
            }

            assertEquals(expected, outcome)
        }
    }
}
