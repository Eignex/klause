package com.eignex.klause.bnb

import com.eignex.klause.arithmetic.nonlinear.RealBox
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue

class SpatialExpressionGraphTest {
    // minimize x - 2 y + 3
    private val graph = SpatialExpressionGraph(
        columns = List(2) { SpatialColumnSpec("c", BnbColumnKind.REAL) },
        linearRows = emptyList(),
        ops = emptyList(),
        objective = SpatialObjective(doubleArrayOf(1.0, -2.0), constant = 3.0),
    )

    @Test
    fun `objective lower bound takes each range at its cheaper end`() {
        val bound = graph.objectiveLowerBound(arrayOf(RealBox(5.0, 9.0), RealBox(-1.0, 4.0)))

        assertTrue(bound <= 0.0)
        assertEquals(0.0, bound, 1e-12)
    }

    @Test
    fun `objective lower bound is open when a range is open on its cheaper side`() {
        val bound = graph.objectiveLowerBound(arrayOf(RealBox(5.0, 9.0), RealBox(0.0, Double.POSITIVE_INFINITY)))

        assertEquals(Double.NEGATIVE_INFINITY, bound)
    }
}
