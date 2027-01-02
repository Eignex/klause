package com.eignex.klause.lp.engine

import com.eignex.klause.simplex.exact.ContinuationDecline
import com.eignex.klause.simplex.exact.ExactContinuationLimits
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.work.WorkCursor
import com.eignex.klause.util.work.WorkStep
import com.eignex.klause.util.work.immediateWork
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.shl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertTrue

class LpExactOptimizationTest {
    @Test
    fun `exact certification should admit a finite endpoint beyond floating range`() {
        val value = BigFraction.ofInteger(BIG_ONE shl 1100)
        val source = model(listOf(ExactLpBounds(lower = ExactLpSide(ExactLpNumber.of(value)))), listOf(one))

        val result = immediateWork { optimize(source) }

        assertEquals(listOf(value), assertIs<LpExactOptimization.Optimum>(result).point)
    }

    @Test
    fun `strict coordinates should attain an objective that is constant along their optimal face`() {
        val source = model(listOf(ExactLpBounds(lower = zero), ExactLpBounds(lower = strictZero)), listOf(one, nil))

        val result = immediateWork { optimize(source) }

        val point = assertIs<LpExactOptimization.Optimum>(result).point
        assertEquals(BigFraction.ZERO, point[0])
        assertTrue(point[1] > BigFraction.ZERO)
    }

    @Test
    fun `a strict side should leave its infimum unattained across a pause`() {
        val source = model(listOf(ExactLpBounds(lower = strictZero)), listOf(one))
        var work = 0L

        val result = WorkCursor<LpExactOptimization> {
            optimize(source, observe = { work += it }) { checkpoint(work) }
        }.use { cursor ->
            assertEquals(WorkStep.Paused, cursor.advance(1))
            val pausedWork = work
            val finished = assertIs<WorkStep.Completed<LpExactOptimization>>(cursor.advance()).value
            assertTrue(work > pausedWork)
            finished
        }

        assertEquals(listOf(BigFraction.ZERO), assertIs<LpExactOptimization.Infimum>(result).endpoint)
    }

    @Test
    fun `an explicit resource limit should terminate exact optimization`() {
        val source = model(listOf(ExactLpBounds(lower = zero)), listOf(one))
        val stops = listOf(
            ExactContinuationLimits(maxPivots = 0) to ContinuationDecline.PIVOTS,
            ExactContinuationLimits(maxTimeNs = 0) to ContinuationDecline.TIME,
        )

        for ((limits, stop) in stops) {
            val result = immediateWork { optimize(source, limits) }

            assertEquals(stop, assertIs<LpExactOptimization.Declined>(result).reason)
        }
    }

    @Test
    fun `a checked improving direction should survive an infeasible primal dual query`() {
        val source = model(listOf(ExactLpBounds()), listOf(one))

        val result = immediateWork { optimize(source) }

        assertEquals(listOf(BigFraction.MINUS_ONE), assertIs<LpExactOptimization.Unbounded>(result).direction)
    }

    @Test
    fun `cancellation at a proof checkpoint should withhold the proof`() {
        val source = model(listOf(ExactLpBounds(lower = zero)), listOf(one))
        var cancelled = false
        var work = 0L

        val result = immediateWork {
            optimize(source, cancellation = ExecutionControl { cancelled }, observe = { work += it }) {
                cancelled = true
            }
        }

        assertEquals(ContinuationDecline.CANCELLED, assertIs<LpExactOptimization.Declined>(result).reason)
        assertTrue(work > 0)
    }

    private val nil = ExactLpNumber.of(0L)
    private val one = ExactLpNumber.of(1L)
    private val zero = ExactLpSide(nil)
    private val strictZero = ExactLpSide(nil, strict = true)

    private fun model(bounds: List<ExactLpBounds>, costs: List<ExactLpNumber>) =
        exactModel(bounds.map { ExactLpColumn(it, integral = false) }, objective = ExactLpObjective(costs))

    private suspend fun optimize(
        source: ExactLpModel,
        limits: ExactContinuationLimits = ExactContinuationLimits(),
        cancellation: ExecutionControl = ExecutionControl.Never,
        observe: (Long) -> Unit = {},
        checkpoint: suspend () -> Unit = {},
    ): LpExactOptimization = optimizeFeasibleExactLp(
        source, limits, cancellation, ProductionLpCertificationPolicy, { work, _, _, _ -> observe(work) },
        checkpoint = checkpoint,
    )
}
