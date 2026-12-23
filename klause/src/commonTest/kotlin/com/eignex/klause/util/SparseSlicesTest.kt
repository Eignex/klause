package com.eignex.klause.util

import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertTrue

class SparseSlicesTest {
    @Test
    fun `scatter should read offset slices and keep cancelled entries touched`() {
        val values = doubleArrayOf(99.0, 99.0, 99.0)
        val marks = IntArray(3)
        val touched = IntArray(4) { -1 }
        val indices = intArrayOf(-1, 2, 0)
        val source = doubleArrayOf(9.0, 9.0, 3.0, 4.0)

        val count = SparseSlices.scatterAxpyUnchecked(1.0, indices, 1, source, 2, 2, values, marks, 7, touched, 1, 0)
        val repeated =
            SparseSlices.scatterAxpyUnchecked(-1.0, indices, 1, source, 2, 2, values, marks, 7, touched, 1, count)

        assertEquals(2, count)
        assertEquals(2, repeated)
        assertContentEquals(intArrayOf(-1, 2, 0, -1), touched)
        assertContentEquals(doubleArrayOf(0.0, 99.0, 0.0), values)
        assertContentEquals(intArrayOf(7, 0, 7), marks)
    }

    @Test
    fun `scatter should apply a zero multiplier to nonfinite values`() {
        val accumulator = DoubleArray(3)

        val count = SparseSlices.scatterAxpyUnchecked(
            0.0, intArrayOf(0, 2), 0, doubleArrayOf(5.0, Double.POSITIVE_INFINITY), 0, 2,
            accumulator, IntArray(3), 3, IntArray(3), 0, 0,
        )

        assertEquals(2, count)
        assertEquals(0.0, accumulator[0])
        assertTrue(accumulator[2].isNaN())
    }

    @Test
    fun `first touch should add onto positive zero`() {
        val accumulator = doubleArrayOf(9.0)

        SparseSlices.scatterAxpyUnchecked(
            1.0, intArrayOf(0), 0, doubleArrayOf(-0.0), 0, 1, accumulator, IntArray(1), 12, IntArray(1), 0, 0,
        )

        assertEquals(0.0.toBits(), accumulator[0].toBits())
    }

    @Test
    fun `clear should reset only the touched window`() {
        val touched = intArrayOf(7, 3, 0, 7)
        val values = doubleArrayOf(-0.0, 2.0, 3.0, 4.0)
        val marks = intArrayOf(5, 5, 5, 5)

        SparseSlices.clearTouchedUnchecked(touched, 1, 2, values, marks)

        assertContentEquals(doubleArrayOf(0.0, 2.0, 3.0, 0.0), values)
        assertEquals(0.0.toBits(), values[0].toBits())
        assertContentEquals(intArrayOf(0, 5, 5, 0), marks)
        assertContentEquals(intArrayOf(7, 3, 0, 7), touched)
    }

    @Test
    fun `empty slices at array ends should do nothing`() {
        val accumulator = doubleArrayOf(1.0)
        val marks = intArrayOf(2)
        val touched = intArrayOf(0)

        val scattered = SparseSlices.scatterAxpyUnchecked(
            1.0, IntArray(0), 0, DoubleArray(0), 0, 0, accumulator, marks, 2, touched, 1, 0,
        )
        SparseSlices.clearTouchedUnchecked(touched, 1, 0, accumulator, marks)

        assertEquals(0, scattered)
        assertContentEquals(doubleArrayOf(1.0), accumulator)
        assertContentEquals(intArrayOf(2), marks)
    }

    @Test
    fun `scatter should accumulate shared indices across calls until clear releases them`() {
        val accumulator = doubleArrayOf(9.0, 9.0, 9.0, 9.0)
        val marks = IntArray(4)
        val touched = IntArray(4)

        var count = SparseSlices.scatterAxpyUnchecked(
            2.0, intArrayOf(3, 1), 0, doubleArrayOf(2.5, -1.5), 0, 2, accumulator, marks, 5, touched, 0, 0,
        )
        count = SparseSlices.scatterAxpyUnchecked(
            1.0, intArrayOf(1, 0), 0, doubleArrayOf(4.0, 2.0), 0, 2, accumulator, marks, 5, touched, 0, count,
        )

        assertEquals(3, count)
        assertContentEquals(intArrayOf(3, 1, 0), touched.copyOf(count))
        assertContentEquals(doubleArrayOf(2.0, 1.0, 9.0, 5.0), accumulator)
        assertContentEquals(intArrayOf(5, 5, 0, 5), marks)

        SparseSlices.clearTouchedUnchecked(touched, 0, count, accumulator, marks)

        assertContentEquals(doubleArrayOf(0.0, 0.0, 9.0, 0.0), accumulator)
        assertContentEquals(IntArray(4), marks)
    }

    @Test
    fun `nrm2 handles overflow underflow long tails and empty input`() {
        assertEquals(0.0, SparseSlices.nrm2(DoubleArray(0)))
        assertEquals(5.0, SparseSlices.nrm2(doubleArrayOf(3.0, -4.0)))
        val big = DoubleArray(67) { 1e200 }
        val expectedBig = 1e200 * kotlin.math.sqrt(67.0)
        assertTrue(kotlin.math.abs(SparseSlices.nrm2(big) - expectedBig) <= 1e-12 * expectedBig)
        val tiny = DoubleArray(67) { 1e-200 }
        val expectedTiny = 1e-200 * kotlin.math.sqrt(67.0)
        assertTrue(kotlin.math.abs(SparseSlices.nrm2(tiny) - expectedTiny) <= 1e-12 * expectedTiny)
        assertTrue(SparseSlices.nrm2(doubleArrayOf(1.0, Double.NaN)).isNaN())
    }
}
