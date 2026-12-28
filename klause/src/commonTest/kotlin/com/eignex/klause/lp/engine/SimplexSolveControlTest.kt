package com.eignex.klause.lp.engine

import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertTrue

class SimplexSolveControlTest {
    @Test
    fun `explicit iteration limit should stop simplex once reached`() {
        val control = SimplexSolveControl(iterationLimit = 5, workLimit = 0L, token = ExecutionControl.Never)

        assertEquals(5L, control.maxIterations)
        assertTrue(control.iterationsRemain(SolveProgress(dualIterations = 4)))
        assertFalse(control.iterationsRemain(SolveProgress(dualIterations = 5)))
    }

    @Test
    fun `explicit float allowance restart limit should stop simplex once reached`() {
        val control = SimplexSolveControl(iterationLimit = 0, workLimit = 0L, token = ExecutionControl.Never)
        control.floatAllowance = LpFloatAllowance(work = 0L, iterations = 0, restarts = 4)

        assertEquals(4, control.maxRestarts)
        assertFalse(control.restartsExhausted(SolveProgress(restarts = 3)))
        assertTrue(control.restartsExhausted(SolveProgress(restarts = 4)))
    }
}
