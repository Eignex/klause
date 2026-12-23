package com.eignex.klause.lp

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.abs
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.plus
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue

class ExactBoundRefutationTest {
    @Test
    fun `wide divisibility should support zero and wide coefficient magnitudes`() {
        val bounds = arrayOf(OpenIntBounds(null, null))
        val magnitude = bigIntOf(Long.MIN_VALUE).abs()
        val cases = listOf(
            Triple(BIG_ZERO, BIG_ONE, true),
            Triple(BIG_ZERO, BIG_ZERO, false),
            Triple(magnitude, magnitude + BIG_ONE, true),
            Triple(magnitude, magnitude, false),
        )
        for ((coefficient, bound, expected) in cases) {
            val row = Linear(intArrayOf(0), arrayOf(coefficient), LinearOp.EQ, bound)

            assertEquals(expected, exactBoundsInfeasible(bounds, listOf(row)))
        }
    }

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

    @Test
    fun `eliminating an open equality into a contradictory inequality should refute`() {
        val bounds = arrayOf(OpenIntBounds(null, null), OpenIntBounds(null, null))
        val equality = Linear(intArrayOf(1, -1), intArrayOf(0, 1), LinearOp.EQ, 0)
        val cases = listOf(
            Linear(intArrayOf(1, -1), intArrayOf(0, 1), LinearOp.LE, -1) to true,
            Linear(intArrayOf(1, -1), intArrayOf(0, 1), LinearOp.LE, 0) to false,
        )
        for ((inequality, expected) in cases) {
            assertEquals(expected, exactBoundsInfeasible(bounds, listOf(equality, inequality)))
        }
    }
}
