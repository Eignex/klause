package com.eignex.klause.lp.optimization

import com.eignex.klause.lp.SOURCE_LP_ADMISSION_WORK
import com.eignex.klause.lp.SourceLpBudget
import com.eignex.klause.lp.SparseSourceLpPolicy
import com.eignex.klause.lp.SparseSourceLpRowPolicy
import com.eignex.klause.lp.engine.ExactLpBounds
import com.eignex.klause.lp.engine.ExactLpColumn
import com.eignex.klause.lp.engine.ExactLpNumber
import com.eignex.klause.lp.engine.ExactLpSide
import com.eignex.klause.lp.engine.LpBoundAssertion
import com.eignex.klause.lp.engine.LpFloatAllowance
import com.eignex.klause.lp.engine.LpFloatTermination
import com.eignex.klause.lp.engine.SourceLpFunding
import com.eignex.klause.simplex.exact.ExactRationalInequality
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs

class NumericalLinearLpTest {
    private val zero = ExactLpSide(ExactLpNumber.of(BigFraction.ZERO))
    private val one = ExactLpSide(ExactLpNumber.of(BigFraction.ONE))
    private val packingRows = listOf(
        exactRow(20L, 0 to 1L, 1 to 2L, 2 to 3L, 3 to 4L),
        exactRow(12L, 0 to 3L, 1 to 1L, 2 to 2L),
        exactRow(15L, 1 to 2L, 2 to 3L, 3 to 1L),
    )

    // Solves `packingRows` under a policy whose own floating allowance ends after one iteration.
    private fun barelyFundedLp(budget: SourceLpBudget) = NumericalLinearLp(
        List(4) {
            ExactLpColumn(ExactLpBounds(zero, ExactLpSide(ExactLpNumber.of(BigFraction.ofLong(10L)))), integral = false)
        },
        listOf(-3L, -2L, -4L, -5L).map { BigFraction.ofLong(it) },
        budget,
        SparseSourceLpPolicy(
            floating = LpFloatAllowance(work = 1L, iterations = 1),
            rowPolicy = SparseSourceLpRowPolicy.UNCONDITIONAL_EQUALITIES,
        ),
    )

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
    fun `repeated non-growing grants stop instead of looping on bounds preparation`() {
        val count = 128
        val columns = List(count) { ExactLpColumn(ExactLpBounds(zero, one), integral = false) }
        val rows = List(count / 2) { i -> exactRow(1L, i * 2 to 1L, i * 2 + 1 to 1L) }
        val bounds = List(count) { i -> LpBoundAssertion(i, false, zero, 0, i + 1) }
        val funding = SourceLpFunding(Long.MAX_VALUE, Long.MAX_VALUE).also { it.grant(Long.MAX_VALUE) }
        val budget = SourceLpBudget(maxOperations = 16, funding = funding)
        val offer = 2L * SOURCE_LP_ADMISSION_WORK + 4L

        for (primeRegion in listOf(false, true)) {
            NumericalLinearLp(columns, List(count) { BigFraction.ONE }, budget).use { lp ->
                if (primeRegion) {
                    val primed = funding.withinWorkAllowance(500_000L) {
                        lp.advance(rows, emptyList(), ExecutionControl.Never, 500_000L, false)
                    }
                    assertIs<NumericalLinearLpResult.Optimal>(primed)
                }
                var last: NumericalLinearLpResult = NumericalLinearLpResult.Paused
                var attempts = 0
                while (last == NumericalLinearLpResult.Paused && attempts < 10) {
                    attempts++
                    last = funding.withinWorkAllowance(offer) {
                        lp.advance(rows, bounds, ExecutionControl.Never, offer, largerPreparationOfferPossible = true)
                    }
                }

                assertIs<NumericalLinearLpResult.Stopped>(last)
            }
        }
    }

    @Test
    fun `root cuts close the gap of a half integral packing row`() {
        val columns = List(2) { ExactLpColumn(ExactLpBounds(zero, one), integral = true) }
        val rows = listOf(exactRow(3L, 0 to 2L, 1 to 2L))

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

    @Test
    fun `node cuts append globally valid cuts from base bounds and keep subsequent child solves tightened`() {
        // min -x0 - x1 + 2*y s.t. 2*x0 + 2*x1 - y <= 3, y >= 0 (unbounded above), x0, x1 in [0, 2] integer.
        // Global MIR cut x0 + x1 - 0.5*y <= 1 tightens both the current node and subsequent children to -1.0.
        val two = ExactLpSide(ExactLpNumber.of(BigFraction.ofLong(2L)))
        val columns = listOf(
            ExactLpColumn(ExactLpBounds(zero, two), integral = true),
            ExactLpColumn(ExactLpBounds(zero, two), integral = true),
            ExactLpColumn(ExactLpBounds(zero, null), integral = false),
        )
        val rows = listOf(exactRow(3L, 0 to 2L, 1 to 2L, 2 to -1L))
        val costs = listOf(BigFraction.MINUS_ONE, BigFraction.MINUS_ONE, BigFraction.ofLong(2L))

        NumericalLinearLp(columns, costs, SourceLpBudget()).use { lp ->
            val node1 = assertIs<NumericalLinearLpResult.Optimal>(
                lp.solve(rows, emptyList(), ExecutionControl.Never),
            )
            val cut1 = assertIs<NumericalLinearLpResult.Optimal>(
                lp.separateNodeCuts(rows, node1, maxCuts = 4, cancellation = ExecutionControl.Never),
            )
            val childBounds = listOf(LpBoundAssertion(0, upper = true, one, witness = 10L, depth = 1))
            val child = assertIs<NumericalLinearLpResult.Optimal>(
                lp.solve(rows, childBounds, ExecutionControl.Never, warm = cut1.basis),
            )

            assertEquals(-1.5, node1.bound, 1e-6)
            assertEquals(-1.0, cut1.bound, 1e-6)
            assertEquals(-1.0, child.bound, 1e-6)
        }
    }

    @Test
    fun `one-shot solve should fund float allowance beyond policy floating defaults`() {
        val funding = SourceLpFunding(1_000_000L, Long.MAX_VALUE).also { it.grant(1_000_000L) }

        val result = barelyFundedLp(SourceLpBudget(maxOperations = 4, funding = funding)).use { lp ->
            lp.solve(packingRows, emptyList(), ExecutionControl.Never)
        }

        assertIs<NumericalLinearLpResult.Optimal>(result)
    }

    @Test
    fun `resumable advance should fund float allowance across slices beyond policy floating defaults`() {
        val funding = SourceLpFunding(1_000_000L, Long.MAX_VALUE).also { it.grant(1_000_000L) }
        val sliceWork = 2L * SOURCE_LP_ADMISSION_WORK + 5_000L

        val result = barelyFundedLp(SourceLpBudget(maxOperations = 8, funding = funding)).use { lp ->
            var last: NumericalLinearLpResult = NumericalLinearLpResult.Paused
            var attempts = 0
            while (last == NumericalLinearLpResult.Paused && attempts < 20) {
                attempts++
                last = funding.withinWorkAllowance(sliceWork) {
                    lp.advance(packingRows, emptyList(), ExecutionControl.Never, sliceWork, false)
                }
            }
            last
        }

        assertIs<NumericalLinearLpResult.Optimal>(result)
    }
}
