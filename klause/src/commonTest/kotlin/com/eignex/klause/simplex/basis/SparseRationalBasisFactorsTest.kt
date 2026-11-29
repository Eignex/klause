package com.eignex.klause.simplex.basis

import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.parseBigInt
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.shl
import com.eignex.util.numbers.times
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertTrue

class SparseRationalBasisFactorsTest {
    @Test
    fun `row scaled factors should solve both directions in source order`() {
        val matrix = List(8) { j ->
            listOf(
                j to BigFraction.of(bigIntOf(j + 2), bigIntOf(j + 3)),
                (j + 1) % 8 to BigFraction.of(bigIntOf(-2), bigIntOf(j + 5)),
            )
        }
        val expected = List(8) { BigFraction.of(bigIntOf(it - 3), bigIntOf(it + 2)) }
        val factors = assertIs<RationalBasisBuild.Ready>(factorRationalColumns(matrix)).factors
        for (transpose in listOf(false, true)) {
            val rhs = MutableList(8) { BigFraction.ZERO }
            for ((column, entries) in matrix.withIndex()) {
                for ((row, value) in entries) {
                    val i = if (transpose) column else row
                    val j = if (transpose) row else column
                    rhs[i] += value * expected[j]
                }
            }

            val solved = assertIs<RationalBasisSolve.Solved>(factors.solve(rhs, transpose))

            assertEquals(expected, solved.values)
        }
    }

    @Test
    fun `exact cancellation during elimination should report rank`() {
        val matrix = List(8) { j ->
            if (j < 2) listOf(0 to BigFraction.ONE, 1 to BigFraction.ONE) else listOf(j to BigFraction.ONE)
        }

        val singular = assertIs<RationalBasisBuild.Singular>(factorRationalColumns(matrix))

        assertEquals(7, singular.rank)
    }

    @Test
    fun `new factor entries should spend the fill allowance`() {
        val matrix = List(8) { j ->
            listOf(j to BigFraction.ofLong(2L), (j + 1) % 8 to BigFraction.ONE)
        }

        val limited = factorRationalColumns(matrix, limits = RationalBasisLimits(fill = 16))

        assertEquals(RationalBasisDecline.FILL, assertIs<RationalBasisBuild.Declined>(limited).reason)
        assertEquals(16, limited.stats.peakFill)
    }

    @Test
    fun `a late zero hinted pivot should retain the cost of the abandoned build`() {
        val matrix = List(8) { j -> listOf(j to BigFraction.ONE) }
        val order = RationalBasisOrder(
            IntArray(8) { it },
            intArrayOf(0, 1, 2, 3, 4, 5, 7, 6),
        )
        val cold = assertIs<RationalBasisBuild.Ready>(factorRationalColumns(matrix))

        val rebuilt = assertIs<RationalBasisBuild.Ready>(factorRationalColumns(matrix, order))
        val limited = factorRationalColumns(matrix, order, RationalBasisLimits(work = cold.stats.work))

        assertEquals(1, rebuilt.stats.fallbacks)
        assertEquals(2, rebuilt.stats.builds)
        assertTrue(rebuilt.stats.work > cold.stats.work)
        assertEquals(RationalBasisDecline.WORK, assertIs<RationalBasisBuild.Declined>(limited).reason)
    }

    @Test
    fun `large independent denominators should not compound across singleton pivots`() {
        val coefficient = BigFraction.of(
            parseBigInt("100000000000000000000000000000000000000000000000003"),
            parseBigInt("100000000000000000000000000000000000000000000000007"),
        )
        val matrix = List(8) { j -> listOf(j to coefficient) }

        val build = assertIs<RationalBasisBuild.Ready>(
            factorRationalColumns(matrix, limits = RationalBasisLimits(bits = 200)),
        )

        assertEquals(0, build.stats.restarts)
        assertEquals(8, build.stats.peakFill)
    }

    @Test
    fun `common integer row factors should not grow through the Schur complement`() {
        val scales = List(8) { (BIG_ONE shl 170) + bigIntOf(it) }
        val matrix = List(8) { j ->
            val next = (j + 1) % 8
            listOf(j to BigFraction.of(scales[j] * bigIntOf(2), BIG_ONE),
                next to BigFraction.of(scales[next], BIG_ONE))
        }

        val built = assertIs<RationalBasisBuild.Ready>(
            factorRationalColumns(matrix, limits = RationalBasisLimits(bits = 220)),
        )

        assertEquals(0, built.stats.restarts)
    }

    @Test
    fun `right hand sides should solve within the source scalar allowance`() {
        val wide = parseBigInt("100000000000000000000000000000000000000000000000007")
        val matrix = List(8) { j ->
            listOf(j to BigFraction.ONE) + if (j == 1) listOf(0 to BigFraction.of(BIG_ONE, wide)) else emptyList()
        }
        val grant = RationalBasisLimits(bits = 200)
        val factors = assertIs<RationalBasisBuild.Ready>(factorRationalColumns(matrix, limits = grant)).factors
        for (transpose in listOf(false, true)) {
            val row = if (transpose) 1 else 0
            val rhs = List(8) { if (it == row) BigFraction.of(wide, BIG_ONE) else BigFraction.ZERO }

            val solved = assertIs<RationalBasisSolve.Solved>(factors.solve(rhs, transpose, grant))

            assertEquals(rhs, solved.values)
        }
    }

    @Test
    fun `denominator clearing fallback should spend only the remaining grant`() {
        val dyadic = BigFraction.of(BIG_ONE, BIG_ONE shl 160)
        val odd = BigFraction.of(BIG_ONE, parseBigInt("100000000000000000000000000000000000000000000000007"))
        val matrix = List(8) { j ->
            listOf(j to BigFraction.ONE) + when (j) {
                1 -> listOf(0 to dyadic)
                2 -> listOf(0 to odd)
                else -> emptyList()
            }
        }
        val limits = RationalBasisLimits(bits = 200)

        val built = assertIs<RationalBasisBuild.Ready>(factorRationalColumns(matrix, limits = limits))
        val scarce = factorRationalColumns(matrix, limits = limits.copy(work = built.stats.work - 1L))

        assertTrue(built.stats.restarts > 0)
        assertEquals(RationalBasisDecline.WORK, assertIs<RationalBasisBuild.Declined>(scarce).reason)
    }

    @Test
    fun `a cancelled build should retain spent work and permit a fresh factorization`() {
        val matrix = List(32) { j ->
            listOf(j to BigFraction.ofLong(2L), (j + 1) % 32 to BigFraction.ONE)
        }
        var polls = 0

        val stopped = factorRationalColumns(matrix, cancellation = ExecutionControl { ++polls > 6 })
        val fresh = factorRationalColumns(matrix)

        assertEquals(RationalBasisDecline.CANCELLED, assertIs<RationalBasisBuild.Declined>(stopped).reason)
        assertTrue(stopped.stats.work > 0)
        assertIs<RationalBasisBuild.Ready>(fresh)
    }
}
