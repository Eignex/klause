package com.eignex.klause.bnb

import com.eignex.klause.arithmetic.nonlinear.NonlinearOperator
import com.eignex.klause.arithmetic.nonlinear.RealBox
import kotlin.test.Test
import kotlin.test.assertIs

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
}
