package com.eignex.klause.solver.validation

import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.util.MeasuredReal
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
    fun `rational tolerance checkBand should distinguish accepted rejected and indeterminate enclosures`() {
        val tol = RationalTolerance.of(0.1, 0.0)
        val upper = BigFraction.ofLong(10L)

        val accepted = tol.checkBand(BigFraction.of(99L, 10L), BigFraction.of(1005L, 100L), null, upper)
        val indeterminate = tol.checkBand(BigFraction.of(1005L, 100L), BigFraction.of(102L, 10L), null, upper)
        val rejected = tol.checkBand(BigFraction.of(102L, 10L), BigFraction.of(105L, 10L), null, upper)

        assertEquals(BigFraction.of(5L, 100L), assertIs<EnclosureBandCheck.Accepted>(accepted).maxViolation)
        assertEquals(BandSide.UPPER, assertIs<EnclosureBandCheck.Indeterminate>(indeterminate).side)
        val rej = assertIs<EnclosureBandCheck.Rejected>(rejected)
        assertEquals(BandSide.UPPER, rej.side)
        assertEquals(BigFraction.of(2L, 10L), rej.leastViolation)
    }

    @Test
    fun `rational tolerance checkBand should shift bound by row offset before sizing relative slack`() {
        val tol = RationalTolerance.of(0.0, 0.01)
        val bound = BigFraction.ofLong(1_000_000L)
        val offset = BigFraction.ofLong(1_000_000L)
        val activity = BigFraction.ofLong(1_000_001L)

        val withoutOffset = tol.checkBand(activity, activity, null, bound)
        val withOffset = tol.checkBand(activity, activity, null, bound, offset = offset)

        assertIs<EnclosureBandCheck.Accepted>(withoutOffset)
        assertIs<EnclosureBandCheck.Rejected>(withOffset)
    }

    @Test
    fun `rational tolerance acceptanceBand should return null when relative tolerance reaches one`() {
        val allReals = RationalTolerance(BigFraction.ZERO, BigFraction.ONE)
        val bounded = RationalTolerance(BigFraction.of(1L, 100L), BigFraction.of(1L, 10L))

        assertNull(allReals.acceptanceBand(BigFraction.ofLong(5L)))
        val band = assertNotNull(bounded.acceptanceBand(BigFraction.ofLong(10L)))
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
    fun `measured distinct should distinguish disjoint duplicate and overlapping intervals`() {
        val disjoint = listOf(MeasuredReal.exact(1.0), MeasuredReal.exact(3.0), MeasuredReal.exact(2.0))
        val duplicate = listOf(MeasuredReal.exact(1.0), MeasuredReal.exact(2.0), MeasuredReal.exact(1.0))
        val overlapping = listOf(MeasuredReal.within(1.0, 2.0), MeasuredReal.within(1.5, 2.5))

        assertEquals(true, measuredDistinct(disjoint))
        assertEquals(false, measuredDistinct(duplicate))
        assertNull(measuredDistinct(overlapping))
    }

    @Test
    fun `measured tolerance should scale row slack and zero exact slack`() {
        val policy = SourceTolerance(
            absolute = SemanticRational.of(BigFraction.of(1L, 1_000L)),
            relative = SemanticRational.of(BigFraction.of(1L, 100L)),
        )
        val tol = MeasuredTolerance(policy)

        assertEquals(MeasuredReal.ZERO, tol.slack(MeasuredReal.exact(100.0), exact = true))
        assertTrue(tol.rowSlack(-2).lower >= 0.004 - 1e-12)
        assertFalse(tol.relativeCoversAll)
    }

    @Test
    fun `complementarityBranchMiss should choose the smallest satisfied branch across endpoints and zero body`() {
        val tol = RationalTolerance.of(0.1, 0.0)
        fun branch(bound: BigFraction, endpoint: BigFraction, wrongSign: BigFraction): BigFraction? {
            val endMiss = if (endpoint > tol.slack(bound)) return null else maxOf(endpoint, BigFraction.ZERO)
            val signMiss = if (wrongSign > tol.absolute) return null else maxOf(wrongSign, BigFraction.ZERO)
            return maxOf(endMiss, signMiss)
        }

        val accepted = complementarityBranchMiss(
            lower = BigFraction.ZERO,
            upper = BigFraction.ofLong(10L),
            value = BigFraction.of(1L, 100L),
            activity = BigFraction.of(5L, 100L),
            order = naturalOrder(),
            subtract = { a, b -> a - b },
            negate = { it.negated() },
            admitBodyZero = { act -> branch(BigFraction.ZERO, BigFraction.ZERO, act.abs()) },
            admitBound = ::branch,
        )
        val rejected = complementarityBranchMiss(
            lower = BigFraction.ZERO,
            upper = BigFraction.ofLong(10L),
            value = BigFraction.ofLong(5L),
            activity = BigFraction.ofLong(1L),
            order = naturalOrder(),
            subtract = { a, b -> a - b },
            negate = { it.negated() },
            admitBodyZero = { act -> branch(BigFraction.ZERO, BigFraction.ZERO, act.abs()) },
            admitBound = ::branch,
        )

        assertEquals(BigFraction.of(1L, 100L), accepted)
        assertNull(rejected)
    }
}
