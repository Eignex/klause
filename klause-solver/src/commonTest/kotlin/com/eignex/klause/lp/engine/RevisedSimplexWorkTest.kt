package com.eignex.klause.lp.engine

import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class RevisedSimplexWorkTest {
    @Test
    fun `a tight work allowance should leave the logical opening usable`() {
        val model = LpBuilder().apply {
            val fixed = addVar(0L, 0L)
            addVar(0L, 1L, cost = 1L)
            repeat(8) { addRow(intArrayOf(fixed), longArrayOf(1L), Relation.LE, 0L) }
        }.build(Sense.MINIMIZE).authorityWorkingModel()
        RevisedSimplex(model, pricing = LpPricingOptions(crashViolatedLogicals = true)).use { solver ->
            assertNotNull(solver.prepareLogicals(ExecutionControl.Never))

            val result = solver.resolveBounds(LpFloatAllowance(work = 16L, iterations = 100))

            assertTrue(assertNotNull(result).optimal)
        }
    }

    @Test
    fun `a refused factor build should retain backend work without installed entries`() {
        RevisedSimplex(coverModel(), pricing = LpPricingOptions(basisEntryLimit = 1L)).use { solver ->
            val result = solver.solve()

            assertNull(result)
            assertTrue(solver.lastMetrics.basisBuildDeclines > 0L)
            assertTrue(solver.lastMetrics.basisBuildWork > 0L)
            assertEquals(0L, solver.lastMetrics.factorEntriesBuilt)
        }
    }

    @Test
    fun `a work budget should stop the solve and still bound below`() {
        val full = RevisedSimplex(coverModel())
        val fullResult = assertNotNull(full.solve(null))
        assertTrue(full.lastMetrics.workOps > 2L, "fixture must cost enough work to halve")

        val capped = RevisedSimplex(coverModel(), workLimit = full.lastMetrics.workOps / 2)
        val cappedResult = assertNotNull(capped.solve(null))

        assertFalse(cappedResult.optimal)
        assertTrue(
            cappedResult.objective <= fullResult.objective + 1e-9,
            "a dual-feasible iterate bounds below: ${cappedResult.objective} vs ${fullResult.objective}",
        )
    }

    @Test
    fun `sparse block diagonal lp should reach optimality within a support-proportional work limit`() {
        // 80 independent 2-variable blocks (m = 80, nnzB ~ 160): each pivot touches only a 1-row block.
        // Dense O(nnzB + updates * m) accounting per FTRAN/BTRAN exceeds 250_000 ops across 80 pivots,
        // whereas hypersparse support accounting completes comfortably below 120_000 ops.
        val blocks = 80
        val model = LpBuilder().apply {
            for (b in 0 until blocks) {
                val x = addVar(0L, 10L, cost = 1L)
                val y = addVar(0L, 10L, cost = 2L)
                addRow(intArrayOf(x, y), longArrayOf(1L, 1L), Relation.GE, 3L)
            }
        }.build(Sense.MINIMIZE)

        RevisedSimplex(model, workLimit = 120_000L).use { solver ->
            val result = assertNotNull(solver.solve())
            assertTrue(result.optimal)
            assertEquals(blocks * 3.0, result.objective, 1e-9)
            for (b in 0 until blocks) {
                assertEquals(3.0, result.primal[2 * b], 1e-9)
                assertEquals(0.0, result.primal[2 * b + 1], 1e-9)
            }
        }
    }
}
