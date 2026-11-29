package com.eignex.klause.factor.global

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.factor.PropagationReasonOracle
import com.eignex.klause.factor.PropagationReasonOracle.Outcome
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.bake
import com.eignex.klause.propagation.propagate
import com.eignex.klause.solver.SolveResult
import kotlin.random.Random
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs

class SymmetricAllDifferentPropagatorTest {

    @Test
    fun `root propagation should accept the identity at the largest int offset`() {
        val offset = Int.MAX_VALUE.toLong()
        val problem = Problem(
            numBoolVars = 0,
            numIntVars = 2,
            intDomains = arrayOf(IntDomain(offset, offset), IntDomain(offset + 1, offset + 1)),
            factors = arrayOf<Factor>(SymmetricAllDifferent(intArrayOf(0, 1), Int.MAX_VALUE)),
        )

        assertIs<PropagationResult.Implied>(problem.propagate())
    }

    @Test
    fun `root propagation should force a mirror beyond the largest int`() {
        val offset = Int.MAX_VALUE.toLong()
        val problem = Problem(
            numBoolVars = 0,
            numIntVars = 2,
            intDomains = arrayOf(IntDomain(offset, offset + 1), IntDomain(offset, offset)),
            factors = arrayOf<Factor>(SymmetricAllDifferent(intArrayOf(0, 1), Int.MAX_VALUE)),
        )

        val implied = assertIs<PropagationResult.Implied>(problem.propagate())

        assertEquals(offset + 1, implied.intValueOrNull(0))
    }

    @Test
    fun `root propagation should reject a nonreciprocal mirror at the largest int offset`() {
        val offset = Int.MAX_VALUE.toLong()
        val problem = Problem(
            numBoolVars = 0,
            numIntVars = 3,
            intDomains = arrayOf(
                IntDomain(offset + 1, offset + 1), IntDomain(offset + 2, offset + 2), IntDomain(offset, offset + 2),
            ),
            factors = arrayOf<Factor>(SymmetricAllDifferent(intArrayOf(0, 1, 2), Int.MAX_VALUE)),
        )

        assertIs<PropagationResult.Unsat>(problem.propagate())
    }

    @Test
    fun `a singleton should force its mirror`() {
        val problem = Problem(
            numBoolVars = 0,
            numIntVars = 4,
            intDomains = arrayOf(IntDomain(2, 2), IntDomain(0, 3), IntDomain(0, 3), IntDomain(0, 3)),
            factors = arrayOf<Factor>(SymmetricAllDifferent(intArrayOf(0, 1, 2, 3))),
        )
        val r = BacktrackSolver(problem.bake()).solve(BacktrackParams(randomSeed = 0L))
        val sat = assertIs<SolveResult.Sat>(r)
        assertEquals(0, sat.assignment.ints[2])
    }

    @Test
    fun `symmetric alldifferent reasons should cover mirror deductions and conflicts`() {
        val rng = Random(0x5A11)
        repeat(2) { iter ->
            val n = 5
            val problem = Problem(
                numBoolVars = 0,
                numIntVars = n,
                intDomains = Array(n) { IntDomain(0, n - 1L) },
                factors = arrayOf<Factor>(SymmetricAllDifferent(IntArray(n) { it })),
            )
            val (first, second, third) = (0 until n).shuffled(rng)
            val outcome = PropagationReasonOracle.assertReasonsImply(problem, "symmetric-alldiff#$iter") { state ->
                state.setInt(first, second.toLong()) &&
                    (iter % 2 == 0 || state.setInt(second, third.toLong()))
            }

            assertEquals(if (iter % 2 == 0) Outcome.DEDUCTION else Outcome.CONFLICT, outcome)
        }
    }
}
