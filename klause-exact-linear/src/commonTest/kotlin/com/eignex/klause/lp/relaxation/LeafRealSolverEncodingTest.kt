package com.eignex.klause.lp.relaxation

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.lp.engine.LpVerdict
import com.eignex.klause.realProblem
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.validation.LeafLinearEncoding
import com.eignex.klause.solver.validation.LeafLinearEncodingProvider
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals

class LeafRealSolverEncodingTest {

    @Test
    fun `leaf solver should honor an injected linear encoding provider`() {
        val problem = realProblem(
            Linear(longArrayOf(), intArrayOf(), doubleArrayOf(1.0), intArrayOf(0), LinearOp.EQ, 1L),
            realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(2.0),
        )
        val sample = Sample(booleanArrayOf(), longArrayOf())
        val cases = listOf(
            LeafLinearEncodingProvider { _, _ -> null } to LpVerdict.INDETERMINATE,
            LeafLinearEncodingProvider { _, _ ->
                object : LeafLinearEncoding {
                    override fun verify(point: Sample, cancellation: ExecutionControl): Boolean = false
                }
            } to LpVerdict.INDETERMINATE,
            LeafLinearEncodingProvider { _, _ ->
                object : LeafLinearEncoding {
                    override fun verify(point: Sample, cancellation: ExecutionControl): Boolean = true
                }
            } to LpVerdict.ATTAINED_OPTIMUM,
        )

        for ((provider, expected) in cases) {
            LeafRealSolver(problem, null, encodingProvider = provider).use { solver ->
                assertEquals(expected, solver.openSolve(sample).complete().verdict)
            }
        }
    }
}
