package com.eignex.klause.lp.engine

import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertTrue

class SimplexSolveControlTest {
    @Test
    fun `unconfigured iteration limit should not cap simplex pivots`() {
        val control = SimplexSolveControl(iterationLimit = 0, workLimit = 0L, token = ExecutionControl.Never)

        assertEquals(Long.MAX_VALUE, control.maxIterations)
        assertTrue(control.iterationsRemain(SolveProgress(dualIterations = 100_000)))
    }

    @Test
    fun `explicit iteration limit should stop simplex once reached`() {
        val control = SimplexSolveControl(iterationLimit = 5, workLimit = 0L, token = ExecutionControl.Never)

        assertEquals(5L, control.maxIterations)
        assertTrue(control.iterationsRemain(SolveProgress(dualIterations = 4)))
        assertFalse(control.iterationsRemain(SolveProgress(dualIterations = 5)))
    }
}
