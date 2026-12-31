package com.eignex.klause.solver.validation

import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.ir.semantic
import com.eignex.klause.util.numeric.MeasuredReal
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class ValidationToleranceTest {
    @Test
    fun `rational tolerance checkBand should classify enclosures within straddling and beyond slack`() {
        val tol = RationalTolerance.of(0.1, 0.0)
        val upper = BigFraction.ofLong(10L)
        val cases = listOf(
            Triple(
                BigFraction.of(99L, 10L),
                BigFraction.of(1005L, 100L),
                EnclosureBandCheck.Accepted(BigFraction.of(5L, 100L)),
            ),
            Triple(
                BigFraction.of(1005L, 100L),
                BigFraction.of(102L, 10L),
                EnclosureBandCheck.Indeterminate(BandSide.UPPER, upper),
            ),
            Triple(
                BigFraction.of(102L, 10L),
                BigFraction.of(105L, 10L),
                EnclosureBandCheck.Rejected(BandSide.UPPER, upper, BigFraction.of(2L, 10L)),
            ),
        )
        for ((least, greatest, expected) in cases) {
            assertEquals(expected, tol.checkBand(least, greatest, lower = null, upper = upper))
        }
    }

    @Test
    fun `rational tolerance checkBand should shift the bound by row offset before sizing relative slack`() {
        val tol = RationalTolerance.of(0.0, 0.01)
        val bound = BigFraction.ofLong(1_000_000L)
        val activity = BigFraction.ofLong(1_000_001L)

        val withoutOffset = tol.checkBand(activity, activity, lower = null, upper = bound)
        val withOffset = tol.checkBand(activity, activity, lower = null, upper = bound, offset = bound)

        assertIs<EnclosureBandCheck.Accepted>(withoutOffset)
        assertIs<EnclosureBandCheck.Rejected>(withOffset)
    }

    @Test
    fun `rational tolerance acceptanceBand should return null when relative tolerance reaches one`() {
        val tol = RationalTolerance(BigFraction.ZERO, BigFraction.ONE)

        assertNull(tol.acceptanceBand(BigFraction.ofLong(5L)))
    }

    @Test
    fun `rational tolerance acceptanceBand should compute exact relative bounds`() {
        val tol = RationalTolerance(BigFraction.of(1L, 100L), BigFraction.of(1L, 10L))

        val band = assertNotNull(tol.acceptanceBand(BigFraction.ofLong(10L)))

        assertEquals(BigFraction.of(90L, 11L), band.lower)
        assertEquals(BigFraction.of(110L, 9L), band.upper)
    }

    @Test
    fun `measured extremum should retain the largest operand error across candidates`() {
        val winner = MeasuredReal.exact(10.0)
        val noisy = MeasuredReal.within(4.0, 6.0)

        val result = measuredExtremum(listOf(noisy, winner), maximum = true)

        assertTrue(result.lower <= 9.0 && result.upper >= 11.0)
    }

    @Test
    fun `measured distinct should classify separated duplicate and overlapping values`() {
        val cases = listOf(
            listOf(MeasuredReal.exact(1.0), MeasuredReal.exact(3.0), MeasuredReal.exact(2.0)) to true,
            listOf(MeasuredReal.exact(1.0), MeasuredReal.exact(2.0), MeasuredReal.exact(1.0)) to false,
            listOf(MeasuredReal.within(1.0, 2.0), MeasuredReal.within(1.5, 2.5)) to null,
        )
        for ((values, expected) in cases) {
            assertEquals(expected, measuredDistinct(values))
        }
    }

    @Test
    fun `measured tolerance should zero slack for exact relations`() {
        val policy = SourceTolerance(
            absolute = BigFraction.of(1L, 1_000L).semantic(),
            relative = BigFraction.of(1L, 100L).semantic(),
        )
        val tol = MeasuredTolerance(policy)

        assertEquals(MeasuredReal.ZERO, tol.slack(MeasuredReal.exact(100.0), exact = true))
    }

    @Test
    fun `measured tolerance should scale row slack by the negative row exponent`() {
        val policy = SourceTolerance(
            absolute = BigFraction.of(1L, 1_000L).semantic(),
            relative = BigFraction.of(1L, 100L).semantic(),
        )
        val tol = MeasuredTolerance(policy)

        assertTrue(tol.rowSlack(-2).lower >= 0.004 - 1e-12)
    }

    @Test
    fun `measured tolerance should preserve undecided magnitudes when relative slack is active`() {
        val policy = SourceTolerance(
            absolute = BigFraction.of(1L, 1_000L).semantic(),
            relative = BigFraction.of(1L, 100L).semantic(),
        )
        val tol = MeasuredTolerance(policy)

        assertFalse(tol.slack(MeasuredReal.exact(1.0), MeasuredReal.UNDECIDED).isDecided)
    }

    @Test
    fun `complementarityBranchMiss should choose the smallest satisfied branch`() {
        val tol = RationalTolerance.of(0.1, 0.0)

        val result = evaluateComplementarity(
            tol = tol,
            lower = BigFraction.ZERO,
            upper = BigFraction.ofLong(10L),
            value = BigFraction.of(1L, 100L),
            activity = BigFraction.of(5L, 100L),
        )

        assertEquals(BigFraction.of(1L, 100L), result)
    }

    @Test
    fun `complementarityBranchMiss should return null when no branch holds`() {
        val tol = RationalTolerance.of(0.1, 0.0)

        val result = evaluateComplementarity(
            tol = tol,
            lower = BigFraction.ZERO,
            upper = BigFraction.ofLong(10L),
            value = BigFraction.ofLong(5L),
            activity = BigFraction.ofLong(1L),
        )

        assertNull(result)
    }

    private fun evaluateComplementarity(
        tol: RationalTolerance,
        lower: BigFraction?,
        upper: BigFraction?,
        value: BigFraction,
        activity: BigFraction,
    ): BigFraction? {
        fun branch(bound: BigFraction, endpoint: BigFraction, wrongSign: BigFraction): BigFraction? {
            val endMiss = if (endpoint > tol.slack(bound)) return null else maxOf(endpoint, BigFraction.ZERO)
            val signMiss = if (wrongSign > tol.absolute) return null else maxOf(wrongSign, BigFraction.ZERO)
            return maxOf(endMiss, signMiss)
        }
        return complementarityBranchMiss(
            lower = lower,
            upper = upper,
            value = value,
            activity = activity,
            order = naturalOrder(),
            subtract = { a, b -> a - b },
            negate = { it.negated() },
            admitBodyZero = { act -> branch(BigFraction.ZERO, BigFraction.ZERO, act.abs()) },
            admitBound = ::branch,
        )
    }
}
