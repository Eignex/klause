package com.eignex.klause.bnb

import com.eignex.klause.arithmetic.nonlinear.RealBox
import com.eignex.klause.ir.nonlinear.NonlinearOperator
import com.eignex.util.numbers.BigFraction
import kotlin.math.abs
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertTrue

class SpatialPropagatorTest {
    @Test
    fun `tiny operand kept off zero by one product refutes another`() {
        // a w = 1512 holds w above 1e-19, and then d w is far above 252.
        val boxes = arrayOf(
            RealBox(4e21, 8e21), RealBox(0.0, 1e-18), RealBox(1512.0, 1512.0), RealBox(4e28, 8e28), RealBox(0.0, 252.0),
        )
        val graph = SpatialExpressionGraph(
            columns = boxes.map { SpatialColumnSpec("c", BnbColumnKind.REAL, it.lower, it.upper) },
            linearRows = emptyList(),
            ops = listOf(
                SpatialOpNode(0, NonlinearOperator.Product, intArrayOf(0, 1), 2),
                SpatialOpNode(1, NonlinearOperator.Product, intArrayOf(3, 1), 4),
            ),
            objective = null,
        )

        assertIs<SpatialPropagationResult.Conflict>(SpatialPropagator.propagateNumerical(graph, boxes))
    }

    @Test
    fun `quotient scaled product tightens quotient bounds and forward repair to quotient tolerance`() {
        val boxes = arrayOf(RealBox(1e-6, 1e-6), RealBox(-20.0, 20.0), RealBox(1e-6, 1e-6))
        val graph = SpatialExpressionGraph(
            columns = boxes.map { SpatialColumnSpec("c", BnbColumnKind.REAL, it.lower, it.upper) },
            linearRows = emptyList(),
            ops = listOf(
                SpatialOpNode(
                    0, NonlinearOperator.Product, intArrayOf(0, 1), 2, readsSlack = true, quotientDivisorArg = 0,
                ),
            ),
            objective = null,
        )

        assertIs<SpatialPropagationResult.Tightened>(
            SpatialPropagator.propagateNumerical(graph, boxes, operatorAbsTol = 1e-7),
        )
        assertTrue(boxes[1].lower >= 1.0 - 2e-7 && boxes[1].upper <= 1.0 + 2e-7, "got ${boxes[1]}")

        val repaired = graph.repairForwardNumerical(doubleArrayOf(-9e-7, 0.5, -9e-7))
        assertEquals(-9e-7, repaired[0])
        assertTrue(abs(repaired[1] - 1.0) <= 1e-12)
        assertEquals(-9e-7, repaired[2])
    }

    @Test
    fun `quotient scaled linear row refutes tiny divisor mismatch`() {
        val boxes = arrayOf(RealBox(1e-7, 5.0))
        val graph = SpatialExpressionGraph(
            columns = listOf(SpatialColumnSpec("x", BnbColumnKind.REAL, 1e-7, 5.0)),
            linearRows = listOf(
                SpatialLinearRow(
                    columns = intArrayOf(0),
                    coefficients = doubleArrayOf(-0.111),
                    lower = 0.0,
                    upper = 0.0,
                    readsSlack = true,
                    exactRowAbsTol = BigFraction.of(1L, 10_000_000L),
                    quotientDivisorCol = 0,
                ),
            ),
            ops = emptyList(),
            objective = null,
        )

        assertIs<SpatialPropagationResult.Conflict>(SpatialPropagator.propagateNumerical(graph, boxes))
    }
}
