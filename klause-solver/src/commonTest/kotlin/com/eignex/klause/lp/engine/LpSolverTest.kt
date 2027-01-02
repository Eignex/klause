package com.eignex.klause.lp.engine

import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class LpSolverTest {

    @Test
    fun `component capability should survive an injected factory decorator`() {
        val model = separateRealRows(50, Relation.LE, 1.0) { addRealVar(0.0, 1.0) }
        val factory = object : DecoratedLpEngineFactory() {
            override fun componentSolver(
                create: () -> RetainedComponentLpSolverCapability,
            ): RetainedComponentLpSolverCapability =
                object : RetainedComponentLpSolverCapability, RetainedLpSolver by create() {}
        }

        val result = solveAndCertify(model, context = LpSolveContext(engineFactory = factory))

        assertEquals(LpVerdict.ATTAINED_OPTIMUM, result.verdict)
    }

    @Test
    fun `newLpSolver should finish disconnected components when the shared work limit covers every block`() {
        val singleWork = newLpSolver(disconnectedCopies(1)).use { solver ->
            assertTrue(assertNotNull(solver.solve()).optimal)
            solver.lastMetrics.workOps
        }

        newLpSolver(disconnectedCopies(3), workLimit = 4L * singleWork + 16L).use { solver ->
            val result = assertNotNull(solver.solve())
            assertTrue(result.optimal)
            assertEquals(LpFloatTermination.OPTIMAL_CANDIDATE, solver.lastTermination)
        }
    }

    private fun disconnectedCopies(count: Int): LpModel = LpBuilder().apply {
        repeat(count) {
            val x = addVar(0L, 5L, cost = 1L)
            addRow(intArrayOf(x), longArrayOf(2L), Relation.GE, 1L)
        }
    }.build(Sense.MINIMIZE)
}
