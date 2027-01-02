package com.eignex.klause.bnb

import com.eignex.klause.ir.nonlinear.NonlinearOperator
import com.eignex.klause.util.ExecutionControl
import kotlin.math.abs
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class SpatialPointPolishTest {
    private fun column(kind: BnbColumnKind, lower: Double, upper: Double) = SpatialColumnSpec("c", kind, lower, upper)

    // y = x^2 and y = target.
    private fun squareRoot(target: Double, kind: BnbColumnKind = BnbColumnKind.REAL) = SpatialPointPolish(
        SpatialExpressionGraph(
            columns = listOf(column(kind, 0.0, 100.0), column(BnbColumnKind.REAL, -10_000.0, 10_000.0)),
            linearRows = listOf(SpatialLinearRow(intArrayOf(1), doubleArrayOf(1.0), lower = target, upper = target)),
            ops = listOf(SpatialOpNode(0, NonlinearOperator.Square, intArrayOf(0), 1)),
            objective = null,
        ),
        tolerance = 1e-6,
    )

    @Test
    fun `a partial Newton step keeps product coordinates consistent with their operands`() {
        val graph = SpatialExpressionGraph(
            columns = listOf(
                column(BnbColumnKind.REAL, 0.0, 4.0),
                column(BnbColumnKind.REAL, 0.0, 4.0),
                column(BnbColumnKind.REAL, 0.0, 16.0),
            ),
            linearRows = listOf(SpatialLinearRow(intArrayOf(2), doubleArrayOf(1.0), lower = 1.0, upper = 1.0)),
            ops = listOf(SpatialOpNode(0, NonlinearOperator.Product, intArrayOf(0, 1), 2)),
            objective = null,
        )
        val polish = SpatialPointPolish(graph, 1e-7, BnbTuning(polishMaxRounds = 1))

        val point = assertNotNull(polish.polish(doubleArrayOf(2.0, 2.0, 4.0), ExecutionControl.Never))

        assertTrue(abs(point[2] - 1.0) < 3.0)
        assertEquals(point[0] * point[1], point[2], 1e-12)
    }

    @Test
    fun `moves a nearby point onto its rows and operators together`() {
        val point = assertNotNull(squareRoot(2.0).polish(doubleArrayOf(1.3, 2.0), ExecutionControl.Never))

        assertTrue(abs(point[0] * point[0] - 2.0) <= 1e-12)
        assertEquals(2.0, point[1], 1e-12)
    }

    @Test
    fun `keeps discrete columns at their values`() {
        val polish = squareRoot(9.0, BnbColumnKind.INTEGER)

        val point = assertNotNull(polish.polish(doubleArrayOf(3.0, 8.0), ExecutionControl.Never))

        assertEquals(3.0, point[0])
        assertEquals(9.0, point[1], 1e-12)
    }

    @Test
    fun `declines a system without a solution`() {
        assertNull(squareRoot(-4.0).polish(doubleArrayOf(0.0, -4.0), ExecutionControl.Never))
    }

    @Test
    fun `re-solves on free columns when an unconstrained step clips a variable bound`() {
        val polish = SpatialPointPolish(
            SpatialExpressionGraph(
                columns = listOf(
                    column(BnbColumnKind.REAL, 0.0, 10.0),
                    column(BnbColumnKind.REAL, 0.0, 10.0),
                    column(BnbColumnKind.REAL, -10.0, 10.0),
                ),
                linearRows = listOf(
                    SpatialLinearRow(intArrayOf(0, 1), doubleArrayOf(1.0, 1.0), lower = 2.0, upper = 2.0),
                ),
                ops = listOf(SpatialOpNode(0, NonlinearOperator.Product, intArrayOf(0, 1), 2)),
                objective = null,
            ),
            tolerance = 1e-6,
        )

        val point = assertNotNull(polish.polish(doubleArrayOf(0.0, 2.0, -0.1), ExecutionControl.Never))

        assertEquals(0.0, point[0], 1e-12)
        assertEquals(2.0, point[1], 1e-12)
        assertEquals(0.0, point[2], 1e-12)
    }

    @Test
    fun `damped backtracking should converge when a full newton step overshoots a nonconvex constraint`() {
        val graph = SpatialExpressionGraph(
            columns = listOf(
                column(BnbColumnKind.REAL, 0.0, 2.0),
                column(BnbColumnKind.REAL, 0.0, 2.0),
                column(BnbColumnKind.REAL, 0.0, 4.0),
            ),
            linearRows = listOf(
                SpatialLinearRow(intArrayOf(0, 1), doubleArrayOf(1.0, 1.0), lower = 2.0, upper = 2.0),
                SpatialLinearRow(intArrayOf(2), doubleArrayOf(1.0), lower = 0.75, upper = 0.75),
            ),
            ops = listOf(SpatialOpNode(0, NonlinearOperator.Product, intArrayOf(0, 1), 2)),
            objective = null,
        )
        val start = doubleArrayOf(0.95, 1.05, 0.75)

        val undamped = SpatialPointPolish(graph, 1e-6, BnbTuning.DEFAULT.copy(polishLineSearchBacktracks = 0))
        assertNull(undamped.polish(start, ExecutionControl.Never))

        val damped = SpatialPointPolish(graph, 1e-6, BnbTuning.DEFAULT)
        val point = assertNotNull(damped.polish(start, ExecutionControl.Never))
        assertEquals(2.0, point[0] + point[1], 1e-9)
        assertEquals(0.75, point[0] * point[1], 1e-9)
        assertEquals(0.75, point[2], 1e-9)
    }

    @Test
    fun `skips duplicate polish when repaired terminal products match previous effective start`() {
        val graph = SpatialExpressionGraph(
            columns = listOf(
                column(BnbColumnKind.REAL, 0.0, 2.0),
                column(BnbColumnKind.REAL, 0.0, 2.0),
                column(BnbColumnKind.REAL, 0.0, 4.0),
            ),
            linearRows = listOf(
                SpatialLinearRow(intArrayOf(0, 1), doubleArrayOf(1.0, 1.0), lower = 2.0, upper = 2.0),
                SpatialLinearRow(intArrayOf(2), doubleArrayOf(1.0), lower = 5.0, upper = 5.0),
            ),
            ops = listOf(SpatialOpNode(0, NonlinearOperator.Product, intArrayOf(0, 1), 2)),
            objective = null,
        )
        val polish = SpatialPointPolish(graph, 1e-6, BnbTuning.DEFAULT)
        var polls = 0
        val counting = ExecutionControl {
            polls++
            false
        }

        polish.polish(doubleArrayOf(1.0, 1.0, 5.0), counting)
        assertTrue(polls > 0)

        polls = 0
        assertNull(polish.polish(doubleArrayOf(1.0, 1.0, 1.0), counting))
        assertEquals(0, polls)

        polish.polish(doubleArrayOf(0.5, 1.5, 0.75), counting)
        assertTrue(polls > 0)
    }

    @Test
    fun `polishes a tiny divisor quotient to unity instead of drifting down the objective`() {
        val graph = SpatialExpressionGraph(
            columns = listOf(
                column(BnbColumnKind.REAL, -5.0, -1e-6),
                column(BnbColumnKind.REAL, -20.0, 20.0),
            ),
            linearRows = emptyList(),
            ops = listOf(
                SpatialOpNode(
                    0, NonlinearOperator.Product, intArrayOf(0, 1), 0, readsSlack = true, quotientDivisorArg = 0,
                ),
            ),
            objective = SpatialObjective(doubleArrayOf(0.0, 1.0)),
        )
        val polish = SpatialPointPolish(graph, 1e-7, BnbTuning.DEFAULT)

        val point = assertNotNull(polish.polish(doubleArrayOf(-1e-6, 0.889), ExecutionControl.Never))

        assertEquals(1.0, point[1], 1e-12)
    }
}
