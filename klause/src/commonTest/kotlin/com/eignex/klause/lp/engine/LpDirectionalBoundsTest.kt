package com.eignex.klause.lp.engine

import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class LpDirectionalBoundsTest {
    @Test
    fun `sparse child prices leave room for both bounds`() {
        val (model, split) = finiteBoundFlip(origin = 7L)
        RevisedSimplex(model).use { solver ->
            assertNotNull(solver.solve())
            val allowance = 320L
            var work = 0L
            val bounds = solver.numericalDirectionalBounds(
                model, split, 7L, allowance, 1.0, ExecutionControl.Never,
            ) { work += it.work }

            val pair = assertNotNull(bounds)
            assertTrue(assertNotNull(pair.down) in 3.0 - 2e-6..3.0)
            assertTrue(assertNotNull(pair.up) in 5.0 - 2e-6..5.0)
            assertTrue(work <= allowance)
        }
    }

    @Test
    fun `one missing direction checks only its child`() {
        val (model, split) = finiteBoundFlip(origin = 7L)
        RevisedSimplex(model).use { solver ->
            assertNotNull(solver.solve())
            var completed = 0

            val bounds = solver.numericalDirectionalBounds(
                model, split, 7L, 320L, null, ExecutionControl.Never, LpProbeDirections.UP,
            ) { completed += it.completed }

            val checked = assertNotNull(bounds)
            assertNull(checked.down)
            assertEquals(5.0, assertNotNull(checked.up), 2e-6)
            assertEquals(1, completed)
        }
    }

    private fun finiteBoundFlip(origin: Long): Pair<LpModel, Int> {
        val model = singleRowLp(longArrayOf(4, 1, 4, -4), Relation.EQ, 4L * origin + 2L) {
            addVar(origin, origin + 2L)
            addVar(0, 1, cost = 1L)
            addVar(0, 1, cost = 8L)
            addVar(0, 1, cost = 10L)
        }
        return assertNotNull(model.authorityState().ownerWorkingModel()) to 0
    }

    @Test
    fun `a zero price logical side declines a positive gain probe`() {
        val state = singleRowLp(longArrayOf(2L), Relation.GE, 1L) { addVar(0, 2) }.authorityState()
        val model = assertNotNull(state.ownerWorkingModel())
        RevisedSimplex(model).use { solver ->
            assertNotNull(solver.solve())
            val declines = ArrayList<LpProbeDecline>()

            solver.numericalDirectionalBounds(
                model, 0, 0L, 20_000L, 1.0, ExecutionControl.Never,
            ) { it.decline?.let(declines::add) }

            assertEquals(listOf(LpProbeDecline.ZERO_LOGICAL_GAIN), declines)
        }
    }
}
