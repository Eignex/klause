package com.eignex.klause.lp

import com.eignex.klause.ir.linear.exactRow
import com.eignex.klause.simplex.exact.ExactDoubleBoundedRow
import com.eignex.klause.util.rows.ExactRationalInequality
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue

class ExactMixedEchelonHermiteTest {

    @Test
    fun `exact reduction should preserve double-bounded activities through mixed recovery`() {
        val source = listOf(
            row(mapOf(0 to 1, 1 to 2, 2 to -2), lower = 1, upper = 1),
            row(mapOf(0 to 1), lower = 0, upper = 0),
        )

        val reduced = checkNotNull(exactMixedEchelonHermite(source, realColumns = 1, integerColumns = 2))
        val transformed = listOf(BigFraction.ofLong(3), BigFraction.ofLong(-2), BigFraction.ofLong(4))
        val recovered = reduced.recover(transformed)

        for (index in source.indices) {
            assertEquals(activity(source[index], recovered), activity(reduced.rows[index], transformed))
        }
    }

    @Test
    fun `exact reduction should scale rational integer tails with their activity range`() {
        val source = listOf(
            row(mapOf(0 to 2, 1 to 1), lower = 1, upper = 3),
            row(mapOf(0 to 1), lower = 1, upper = 2),
        )

        val reduced = checkNotNull(exactMixedEchelonHermite(source, realColumns = 1, integerColumns = 1))
        val transformed = listOf(BigFraction.ofLong(2), BigFraction.ofLong(5))
        val recovered = reduced.recover(transformed)
        val factor = reduced.rows[1].lower * source[1].lower.reciprocal()

        assertEquals(source[1].lower * factor, reduced.rows[1].lower)
        assertEquals(source[1].inequality.rhs * factor, reduced.rows[1].upper)
        assertEquals(activity(source[1], recovered) * factor, activity(reduced.rows[1], transformed))
    }

    @Test
    fun `forward substitution should detect an integer contradiction behind a real pivot`() {
        val source = listOf(
            row(mapOf(0 to 1, 1 to 2, 2 to -2), lower = 1, upper = 1),
            row(mapOf(0 to 1), lower = 0, upper = 0),
        )

        val reduced = checkNotNull(exactMixedEchelonHermite(source, realColumns = 1, integerColumns = 2))
        val bounds = exactMixedTriangularBounds(reduced)

        assertTrue(bounds.inconsistent)
        assertEquals(BIG_ONE, bounds.realLower[0]?.num)
    }

    @Test
    fun `exact reduction should drop explicit zero coefficients from source inequalities`() {
        val source = listOf(
            ExactDoubleBoundedRow(
                0,
                ExactRationalInequality(
                    intArrayOf(0, 1),
                    listOf(BigFraction.ONE, BigFraction.ZERO),
                    BigFraction.ofLong(2),
                ),
                BigFraction.ONE,
            ),
        )

        val reduced = checkNotNull(exactMixedEchelonHermite(source, realColumns = 1, integerColumns = 1))
        val bounds = exactMixedTriangularBounds(reduced)

        assertEquals(setOf(0), reduced.rows.single().coefficients.keys)
        assertEquals(BigFraction.ONE, bounds.realLower[0])
        assertEquals(BigFraction.ofLong(2), bounds.realUpper[0])
    }

    private fun row(coefficients: Map<Int, Long>, lower: Long, upper: Long): ExactDoubleBoundedRow =
        ExactDoubleBoundedRow(
            0,
            exactRow(coefficients.mapValues { BigFraction.ofLong(it.value) }, BigFraction.ofLong(upper)),
            BigFraction.ofLong(lower),
        )

    private fun activity(row: ExactDoubleBoundedRow, values: List<BigFraction>): BigFraction =
        row.inequality.columns.indices.fold(BigFraction.ZERO) { sum, index ->
            sum + row.inequality.coefficients[index] * values[row.inequality.columns[index]]
        }

    private fun activity(row: ExactMixedBoundedRow, values: List<BigFraction>): BigFraction =
        row.coefficients.entries.fold(
            BigFraction.ZERO,
        ) { sum, (column, coefficient) -> sum + coefficient * values[column] }
}
