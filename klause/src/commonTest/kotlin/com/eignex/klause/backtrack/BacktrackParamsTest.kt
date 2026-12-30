package com.eignex.klause.backtrack

import com.eignex.klause.solver.resources.NodeBudget
import kotlin.test.Test
import kotlin.test.assertEquals

class BacktrackParamsTest {
    @Test
    fun `LP admission horizon saturates for large node allowances`() {
        val params = BacktrackParams(randomSeed = 0L, nodeBudget = NodeBudget(1_000_000_000_000_000L))

        val horizon = params.lpParams().componentReuseWorkHorizon

        assertEquals(Long.MAX_VALUE, horizon)
    }
}
