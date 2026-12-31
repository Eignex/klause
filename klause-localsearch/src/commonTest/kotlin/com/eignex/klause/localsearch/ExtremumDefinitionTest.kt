package com.eignex.klause.localsearch

import com.eignex.klause.factor.arithmetic.ArrayMinMax
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.util.Cancellation
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import kotlin.test.Test
import kotlin.test.assertEquals

class ExtremumDefinitionTest {
    @Test
    fun `a reverse affine chain above a maximum should fit a linear work allowance`() {
        val depth = 256
        val factors = Array<Factor>(depth + 1) { i ->
            val output = depth + 2 - i
            if (i == depth) ArrayMinMax(2, intArrayOf(0, 1), true)
            else Linear(intArrayOf(1, -1), intArrayOf(output, output - 1), LinearOp.EQ, 1)
        }
        val hints = IntArray(depth + 1) { it + 2 }
        var work = 0L
        val stop = ExecutionControl(Cancellation { work >= 32L * depth }, WorkMeter { work += it })

        val definitions = extremumDefinitions(factors, depth + 3, hints, stop)

        assertEquals(hints.toList(), definitions.map { it.variable })
    }

    @Test
    fun `a newly needed input should wait for earlier rows until the next pass`() {
        val factors = arrayOf<Factor>(
            Linear(intArrayOf(1, -1), intArrayOf(0, 3), LinearOp.EQ, 0),
            Linear(intArrayOf(2, -1), intArrayOf(3, 4), LinearOp.EQ, 0),
            Linear(intArrayOf(2, -1), intArrayOf(4, 5), LinearOp.EQ, 0),
            ArrayMinMax(2, intArrayOf(1, 4), true),
        )

        val definitions = extremumDefinitions(factors, 6, intArrayOf(2, 3, 4, 5))

        assertEquals(listOf(2, 4, 5, 3), definitions.map { it.variable })
    }
}
