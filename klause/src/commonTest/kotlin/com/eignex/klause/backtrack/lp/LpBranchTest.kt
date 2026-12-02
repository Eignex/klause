package com.eignex.klause.backtrack.lp

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem
import kotlin.test.Test
import kotlin.test.assertEquals

class LpBranchTest {
    @Test
    fun `automatic directional advice requires enough free binary columns`() {
        val binary = IntDomain(0, 1)
        val row = Linear(longArrayOf(1L), intArrayOf(0), LinearOp.GE, 0L)
        for ((domains, expected) in listOf(
            List(8) { binary } to true,
            List(7) { binary } to false,
            (List(7) { binary } + IntDomain(0, 0)) to false,
            (List(7) { binary } + IntDomain(0, 2)) to false,
        )) {
            val problem = Problem(0, domains.size, domains.toTypedArray(), arrayOf<Factor>(row, row))

            assertEquals(expected, problem.supportsAutomaticDirectionalGains(), domains.toString())
        }
    }
}
