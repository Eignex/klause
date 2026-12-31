package com.eignex.klause.lp.engine

import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNull

class LpComponentStagingTest {
    @Test
    fun `an exhausted construction reservation should not offer an unbounded grant`() {
        val staging = LpComponentStaging(6L, ExecutionControl.Never)
        staging.reserveConstruction(6L)

        val allowance = staging.beginConstruction()

        assertNull(allowance)
        assertEquals(6L, staging.reservedConstructionWork)
    }
}
