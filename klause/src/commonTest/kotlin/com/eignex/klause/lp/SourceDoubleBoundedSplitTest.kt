package com.eignex.klause.lp

import com.eignex.klause.simplex.exact.ExactDoubleBoundedSplit
import com.eignex.klause.simplex.exact.ExactRationalInequality
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertSame

class SourceDoubleBoundedSplitTest {
    @Test
    fun `rows bounded only by their combination should get their tightest lower bounds`() {
        val rows = listOf(row(4, 1, 1), row(0, -1, 0), row(0, 0, -1))

        val split = assertIs<ExactDoubleBoundedSplit.Split>(split(rows))

        assertEquals(emptyList(), split.unbounded)
        assertEquals(listOf(0L, -4L, -4L).map(BigFraction::ofLong), split.bounded.map { it.lower })
    }

    @Test
    fun `rows that a common direction decreases should stay out of the bounded part`() {
        val rows = listOf(row(4, 1, 1), row(3, 2, 0), row(-1, -2, 0))

        val split = assertIs<ExactDoubleBoundedSplit.Split>(split(rows))

        assertEquals(listOf(0), split.unbounded)
        assertEquals(listOf(1L, -3L).map(BigFraction::ofLong), split.bounded.map { it.lower })
    }

    @Test
    fun `a combination of rows with negative slack should refute them`() {
        assertIs<ExactDoubleBoundedSplit.Infeasible>(split(listOf(row(-1, 1, 1), row(0, -1, 0), row(0, 0, -1))))
    }

    @Test
    fun `a strict row in a combination without slack should refute the rows`() {
        val strict = ExactRationalInequality(intArrayOf(0, 1), List(2) { BigFraction.ONE }, BigFraction.ZERO, true)

        assertIs<ExactDoubleBoundedSplit.Infeasible>(split(listOf(strict, row(0, -1, 0), row(0, 0, -1))))
    }

    @Test
    fun `crossed opposite bounds should not publish an unexplained contradiction`() {
        assertIs<ExactDoubleBoundedSplit.Unknown>(split(listOf(row(0, 1, 0), row(-1, -1, 0))))
    }

    @Test
    fun `constant source rows should retain strictness and exact zero activity`() {
        for (strict in listOf(false, true)) {
            val row = ExactRationalInequality(intArrayOf(0), listOf(BigFraction.ZERO), BigFraction.ZERO, strict)

            val split = assertIs<ExactDoubleBoundedSplit.Split>(split(listOf(row)))

            assertSame(row, split.bounded.single().inequality)
            assertEquals(BigFraction.ZERO, split.bounded.single().lower)
        }
    }

    private fun split(rows: List<ExactRationalInequality>): ExactDoubleBoundedSplit =
        sourceDoubleBoundedSplit(rows, 2, SourceLpBudget(), ExecutionControl.Never)

    private fun row(bound: Long, vararg coefficients: Long): ExactRationalInequality {
        val columns = coefficients.indices.filter { coefficients[it] != 0L }
        return ExactRationalInequality(
            columns.toIntArray(), columns.map { BigFraction.ofLong(coefficients[it]) }, BigFraction.ofLong(bound),
        )
    }
}
