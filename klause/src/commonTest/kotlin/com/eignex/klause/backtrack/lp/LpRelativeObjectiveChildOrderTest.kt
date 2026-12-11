package com.eignex.klause.backtrack.lp

import com.eignex.klause.solver.objective.LinearObjective
import kotlin.test.Test
import kotlin.test.assertFalse
import kotlin.test.assertTrue

class LpRelativeObjectiveChildOrderTest {
    @Test
    fun `one possible competitor leaves relative child order disabled`() {
        val objective = LinearObjective(intCoefficients = longArrayOf(1L, 2L, 3L))

        assertFalse(LpRelativeObjectiveChildOrder.supports(objective))
    }

    @Test
    fun `two possible competitors admit relative child order`() {
        val objective = LinearObjective(intCoefficients = longArrayOf(1L, -3L, 3L))

        assertTrue(LpRelativeObjectiveChildOrder.supports(objective))
    }
}
