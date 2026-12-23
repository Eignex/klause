package com.eignex.klause.lp.optimization

import com.eignex.klause.lp.SOURCE_LP_ADMISSION_WORK
import com.eignex.klause.lp.SourceLpBudget
import com.eignex.klause.lp.SourceLpFunding
import com.eignex.klause.lp.engine.ExactLpBounds
import com.eignex.klause.lp.engine.ExactLpColumn
import com.eignex.klause.lp.engine.ExactLpNumber
import com.eignex.klause.lp.engine.ExactLpSide
import com.eignex.klause.lp.engine.LpBoundAssertion
import com.eignex.klause.lp.engine.LpFloatTermination
import com.eignex.klause.simplex.exact.ExactRationalInequality
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs

class NumericalLinearLpTest {
    @Test
    fun `a full grant below admission work stops the query`() {
        val funding = SourceLpFunding(Long.MAX_VALUE, Long.MAX_VALUE).also { it.grant(Long.MAX_VALUE) }
        val budget = SourceLpBudget(maxOperations = 1, funding = funding)
        val offer = 2L * SOURCE_LP_ADMISSION_WORK
        val bounds = emptyList<LpBoundAssertion>()

        val result = NumericalLinearLp(emptyList(), emptyList(), budget).use { lp ->
            funding.withinWorkAllowance(offer) {
                lp.advance(emptyList(), bounds, ExecutionControl.Never, offer, largerPreparationOfferPossible = false)
            }
        }

        assertEquals(NumericalLinearLpResult.Stopped(LpFloatTermination.WORK), result)
    }

    @Test
    fun `a renewed grant completes the same pinned relaxation`() {
        val zero = ExactLpSide(ExactLpNumber.of(BigFraction.ZERO))
        val one = ExactLpSide(ExactLpNumber.of(BigFraction.ONE))
        val columns = listOf(ExactLpColumn(ExactLpBounds(zero, one), integral = false))
        val rows = emptyList<ExactRationalInequality>()
        val bounds = listOf(LpBoundAssertion(0, false, one, 0, 1))
        val funding = SourceLpFunding(Long.MAX_VALUE, Long.MAX_VALUE).also { it.grant(Long.MAX_VALUE) }
        val budget = SourceLpBudget(maxOperations = 1, funding = funding)
        val lp = NumericalLinearLp(columns, listOf(BigFraction.ONE), budget)
        val short = 2L * SOURCE_LP_ADMISSION_WORK + 2L
        val full = 100_000L

        lp.use {
            val initial = funding.withinWorkAllowance(short) {
                lp.advance(rows, bounds, ExecutionControl.Never, short, largerPreparationOfferPossible = true)
            }
            val resumed = funding.withinWorkAllowance(full) {
                lp.advance(rows, bounds, ExecutionControl.Never, full, largerPreparationOfferPossible = false)
            }

            assertEquals(NumericalLinearLpResult.Paused, initial)
            assertEquals(1.0, assertIs<NumericalLinearLpResult.Optimal>(resumed).point.single())
        }
    }

    @Test
    fun `root cuts close the gap of a half integral packing row`() {
        val zero = ExactLpSide(ExactLpNumber.of(BigFraction.ZERO))
        val one = ExactLpSide(ExactLpNumber.of(BigFraction.ONE))
        val columns = List(2) { ExactLpColumn(ExactLpBounds(zero, one), integral = true) }
        val rows = listOf(
            ExactRationalInequality(intArrayOf(0, 1), List(2) { BigFraction.ofLong(2L) }, BigFraction.ofLong(3L)),
        )

        NumericalLinearLp(columns, List(2) { BigFraction.MINUS_ONE }, SourceLpBudget()).use { lp ->
            val initial = assertIs<NumericalLinearLpResult.Optimal>(
                lp.solve(rows, emptyList(), ExecutionControl.Never),
            )
            val tightened = assertIs<NumericalLinearLpResult.Optimal>(
                lp.separateRootCuts(rows, initial, ExecutionControl.Never),
            )

            assertEquals(-1.5, initial.bound, 1e-6)
            assertEquals(-1.0, tightened.bound, 1e-6)
        }
    }
}
