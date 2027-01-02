package com.eignex.klause.arithmetic.difference

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import kotlin.test.Test
import kotlin.test.assertEquals

class DifferenceFragmentsTest {
    @Test
    fun `complete difference coverage should require only difference and boolean rows`() {
        val cases = listOf(
            Linear(intArrayOf(1, -1), intArrayOf(0, 1), LinearOp.LE, 3) to true,
            Clause(intArrayOf(Lit.make(0, true))) to true,
            Linear(intArrayOf(2, -1), intArrayOf(0, 1), LinearOp.LE, 3) to false,
            Linear.reified(Lit.make(0, true), intArrayOf(1, -1), intArrayOf(0, 1), LinearOp.EQ, 3) to false,
        )
        for ((factor, expected) in cases) {
            assertEquals(expected, isDifferenceFactor(factor), factor.toString())
        }
    }
}
