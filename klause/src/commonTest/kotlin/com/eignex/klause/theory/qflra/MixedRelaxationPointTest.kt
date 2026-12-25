package com.eignex.klause.theory.qflra

import com.eignex.klause.lp.exactColumnLower
import com.eignex.klause.lp.exactColumnUpper
import com.eignex.klause.lp.satisfiesSourceRows
import com.eignex.klause.simplex.exact.ExactRationalInequality
import com.eignex.klause.util.Cancellation
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.shl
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
    fun `a tiny coordinate should not be pinned to the bound it nearly meets`() {
        val modulus = BigFraction.ofLong(1L shl 32)
        val rows = listOf(
            exactColumnLower(1, BigFraction.ZERO),
            exactColumnLower(0, BigFraction.ONE),
            ExactRationalInequality(intArrayOf(0, 1), listOf(BigFraction.ONE, modulus.negated()), BigFraction.ZERO),
        )
        val primal = doubleArrayOf(1.0, 1.0 / (1L shl 32))

        val point = recoverRelaxationPoint(2, primal, rows, ExecutionControl.Never)

        assertEquals(listOf(BigFraction.ONE, modulus.reciprocal()), point)
    }

    @Test
    fun `a contradiction below float tolerance should cite only its own rows`() {
        val modulus = BigFraction.ofLong(1L shl 32)
        val rows = listOf(
            exactColumnLower(2, BigFraction.ZERO),
            exactColumnLower(0, BigFraction.ONE),
            ExactRationalInequality(intArrayOf(0, 1), listOf(BigFraction.ONE, modulus.negated()), BigFraction.ZERO),
            exactColumnUpper(1, BigFraction.ZERO),
        )
        val primal = doubleArrayOf(1.0, 1.0 / (1L shl 32), 0.0)
        val contradictions = ArrayList<RefutedIntegerGuess>()

        val point = recoverRelaxationPoint(
            3, primal, rows, ExecutionControl.Never, onContradiction = contradictions::add,
        )

        assertNull(point)
        assertEquals(listOf(1, 2, 3), contradictions.single().sourceRows.toList())
    }

    @Test
    fun `a row violated below float tolerance should replace the bound the float optimum rests on`() {
        val near = BigFraction.of(1L, 1_000_000_000L)
        val rows = listOf(exactColumnLower(0, BigFraction.ZERO), exactColumnLower(0, near))

        val point = recoverRelaxationPoint(1, doubleArrayOf(0.0), rows, ExecutionControl.Never)

        assertEquals(listOf(near), point)
    }

    @Test
    fun `relaxation recovery should handle past ten thousand columns`() {
        val columns = 10_001
        val three = BigFraction.ofLong(3)
        val total = BigFraction.ofLong(400_000_000_000_001L)
        val rows = listOf(
            ExactRationalInequality(intArrayOf(0, 1), listOf(three, BigFraction.MINUS_ONE), BigFraction.ZERO),
            ExactRationalInequality(intArrayOf(0, 1), listOf(three.negated(), BigFraction.ONE), BigFraction.ZERO),
            exactColumnLower(1, total),
        )
        val primal = DoubleArray(columns)
        primal[0] = total.toDouble() / 3.0
        primal[1] = total.toDouble()

        val point = assertNotNull(recoverRelaxationPoint(columns, primal, rows, ExecutionControl.Never))

        assertEquals(total * three.reciprocal(), point[0])
        assertTrue(point.satisfiesSourceRows(rows))
    }

    @Test
    fun `relaxation recovery should handle wide scalars past 4096 bits when funded`() {
        val three = BigFraction.ofLong(3)
        val scale = BIG_ONE shl 5000
        val total = BigFraction.of(scale + BIG_ONE, scale)
        val rows = listOf(
            ExactRationalInequality(intArrayOf(0, 1), listOf(three, BigFraction.MINUS_ONE), BigFraction.ZERO),
            ExactRationalInequality(intArrayOf(0, 1), listOf(three.negated(), BigFraction.ONE), BigFraction.ZERO),
            exactColumnLower(1, total),
            exactColumnUpper(1, total),
        )
        val primal = doubleArrayOf(1.0 / 3.0, 1.0)

        val point = assertNotNull(recoverRelaxationPoint(2, primal, rows, ExecutionControl.Never))

        assertEquals(total * three.reciprocal(), point[0])
        assertEquals(total, point[1])
        assertTrue(point.satisfiesSourceRows(rows))

        var charged = 0L
        val tight = ExecutionControl(Cancellation { charged >= 500L }, WorkMeter { charged += it })
        assertNull(recoverRelaxationPoint(2, primal, rows, tight))
        assertTrue(charged >= 500L)
    }
}
