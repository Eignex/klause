package com.eignex.klause.factor.global

import com.eignex.klause.factor.PropagationReasonOracle
import com.eignex.klause.factor.PropagationReasonOracle.Outcome
import com.eignex.klause.intProblem
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.propagate
import kotlin.random.Random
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
        val rng = Random(0x5A11)
        repeat(2) { iter ->
            val n = 5
            val problem = intProblem(SymmetricAllDifferent(IntArray(n) { it }), *Array(n) { IntDomain(0, n - 1L) })
            val (first, second, third) = (0 until n).shuffled(rng)
            val outcome = PropagationReasonOracle.assertReasonsImply(problem, "symmetric-alldiff#$iter") { state ->
                state.setInt(first, second.toLong()) &&
                    (iter % 2 == 0 || state.setInt(second, third.toLong()))
            }

            assertEquals(if (iter % 2 == 0) Outcome.DEDUCTION else Outcome.CONFLICT, outcome)
        }
    }
}
