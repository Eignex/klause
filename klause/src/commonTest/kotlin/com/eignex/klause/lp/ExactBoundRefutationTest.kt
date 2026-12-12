package com.eignex.klause.lp

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertTrue

class ExactBoundRefutationTest {
    @Test
    fun `an indivisible equality should refute before later rows exhaust preparation`() {
        val bounds = arrayOf(OpenIntBounds(null, null))
        val constraints = listOf(
            Linear(intArrayOf(2), intArrayOf(0), LinearOp.EQ, 1),
            Linear(intArrayOf(2), intArrayOf(0), LinearOp.LE, 10),
        )
        var polls = 0

        val refuted = exactBoundsInfeasible(bounds, constraints, ExecutionControl { ++polls > 2 })

        assertTrue(refuted)
    }
}
