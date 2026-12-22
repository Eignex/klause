package com.eignex.klause.theory.qflra

import com.eignex.klause.lp.exactColumnLower
import com.eignex.klause.lp.exactColumnUpper
import com.eignex.klause.lp.satisfiesSourceRows
import com.eignex.klause.simplex.exact.ExactRationalInequality
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class MixedRelaxationPointTest {
    @Test
    fun `tight rows should recover a fractional vertex beyond the precision of its float coordinates`() {
        val three = BigFraction.ofLong(3)
        val total = BigFraction.ofLong(400_000_000_000_001L)
        val rows = listOf(
            ExactRationalInequality(intArrayOf(0, 1), listOf(three, BigFraction.MINUS_ONE), BigFraction.ZERO),
            ExactRationalInequality(
                intArrayOf(0, 1),
                listOf(three.negated(), BigFraction.ONE),
                BigFraction.ZERO,
            ),
            exactColumnLower(1, total),
        )
        val primal = doubleArrayOf(total.toDouble() / 3.0, total.toDouble())

        val point = assertNotNull(recoverRelaxationPoint(2, primal, rows, ExecutionControl.Never))

        assertEquals(total * three.reciprocal(), point[0])
        assertTrue(point.satisfiesSourceRows(rows))
    }

    @Test
    fun `a float optimum of contradictory rows should not supply a point`() {
        val gap = BigFraction.of(999_999_999L, 1_000_000_000L)
        val rows = listOf(exactColumnLower(0, BigFraction.ONE), exactColumnUpper(0, gap))

        val point = recoverRelaxationPoint(1, doubleArrayOf(1.0), rows, ExecutionControl.Never)

        assertNull(point)
    }
}
