package com.eignex.klause.presolve

import com.eignex.klause.solver.objective.LinearObjective
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNull

class PresolveContextJvmTest {
    @Test
    fun `Boolean coefficient lookup accepts defaults from a wider value type`() {
        val context = PresolveContext.of(LinearObjective(boolWeights = longArrayOf(0, 7)))
        val coefficients: Map<Int, Number?> = context.objectiveBoolCoeffs

        assertNull(coefficients.getOrDefault(0, null))
        assertEquals(7L, coefficients.getOrDefault(1, null))
        assertEquals(3.5, coefficients.getOrDefault(0, 3.5))
    }
}
