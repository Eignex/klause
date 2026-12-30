package com.eignex.klause.portfolio

import com.eignex.klause.engine.GapBoundedSearch
import com.eignex.klause.engine.ResumableSearch
import com.eignex.klause.engine.inSourceOrder
import com.eignex.klause.ir.BooleanSourceLayout
import com.eignex.klause.ir.OptimalityTolerance
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solution.NumberedBooleanScope
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.objective.OptimalityGap
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.bigIntOf
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.time.TestTimeSource

class PortfolioOptimalityGapTest {
    private val gap = OptimalityGap(
        OptimalityTolerance(relative = SemanticRational.of(bigIntOf(1), bigIntOf(10_000))), integral = true,
    )

    @Test
    fun `a published exact floor should close its accepted incumbent without a positive gap`() {
        val bounds = SharedObjectiveBound()
        val arm = GapScript(listOf(2.0), null, Double.POSITIVE_INFINITY) { bounds.publish(2.0) }

        val result = run(arm, ExecutionControl { arm.sliceCount >= 4 }, bounds, LinearObjective(constant = 2L), null)

        assertIs<MinimizeResult.Optimal>(result)
    }

    @Test
    fun `a rounded down incumbent should not meet a lower exact source floor`() {
        val bounds = SharedObjectiveBound()
        val arm = GapScript(listOf(9_007_199_254_740_992.0), null, Double.POSITIVE_INFINITY) {
            bounds.publish(9_007_199_254_740_992.0)
        }

        val result = run(arm, ExecutionControl { arm.sliceCount >= 4 }, bounds,
            LinearObjective(constant = 9_007_199_254_740_993L), null)

        assertIs<MinimizeResult.BestFound>(result)
    }

    @Test
    fun `a scalar match without exact objective capture should not close the source`() {
        val bounds = SharedObjectiveBound()
        val arm = GapScript(listOf(2.0), null, Double.POSITIVE_INFINITY) { bounds.publish(2.0) }

        val result = run(arm, ExecutionControl { arm.sliceCount >= 4 }, bounds, tolerance = null)

        assertIs<MinimizeResult.BestFound>(result)
    }

    @Test
    fun `gap scoped facts should not establish an exact source closure`() {
        val bounds = SharedObjectiveBound()
        val arm = GapScript(listOf(2.0), null, 1.0) { bounds.publish(2.0) }

        val result = run(arm, ExecutionControl { arm.sliceCount >= 4 }, bounds, LinearObjective(constant = 2L), null)

        assertIs<MinimizeResult.BestFound>(result)
    }

    @Test
    fun `an arm ahead of the pool should be credited only the bound its own search proved`() {
        // The pool reads 1,000,100 while the arm prunes under the gap cutoff of its own 1,000,050.
        val arm = GapScript(listOf(1_000_100.0), MinimizeResult.BestFound(EMPTY, 1_000_050.0,
            TerminationReason.SearchExhausted), gap.cutoff(1_000_050.0))

        val result = assertIs<MinimizeResult.Optimal>(run(arm, ExecutionControl.Never))

        assertEquals(1_000_050.0, result.objective)
        assertEquals(999_950.0, result.gapBound)
    }

    @Test
    fun `a published bound within the gap of the pooled incumbent should end the run with that bound`() {
        val bounds = SharedObjectiveBound()
        val arm = GapScript(listOf(1_000_050.0), null, Double.POSITIVE_INFINITY) { bounds.publish(999_990.0) }

        val result = assertIs<MinimizeResult.Optimal>(run(arm, ExecutionControl.Never, bounds))

        assertEquals(999_990.0, result.gapBound)
    }

    @Test
    fun `an unpublished bound should never end the run`() {
        val arm = GapScript(listOf(1_000_050.0), null, Double.POSITIVE_INFINITY)

        val result = run(arm, ExecutionControl { arm.sliceCount >= 4 }, SharedObjectiveBound())

        assertIs<MinimizeResult.BestFound>(result)
    }

    @Test
    fun `a renumbered arm should preserve its gap floor in a directly built portfolio`() {
        val bounds = SharedObjectiveBound()
        val scope = NumberedBooleanScope(
            checkNotNull(BooleanSourceLayout.Builder(2).apply { include(1) }.build()),
            Assumptions.None,
        )
        val inner = GapScript(
            listOf(2.0),
            null,
            1.0,
            sample = Sample(BooleanArray(1), LongArray(0)),
        ) { bounds.publish(2.0) }

        val result = run(
            inner.inSourceOrder(scope),
            ExecutionControl { inner.sliceCount >= 4 },
            bounds,
            LinearObjective(constant = 2L),
            null,
        )

        assertIs<MinimizeResult.BestFound>(result)
    }

    @Test
    fun `a renumbered arm gap floor should cap a peer arm exhaustion bound in a directly built portfolio`() {
        val scope = NumberedBooleanScope(
            checkNotNull(BooleanSourceLayout.Builder(2).apply { include(1) }.build()),
            Assumptions.None,
        )
        val compact = Sample(BooleanArray(1), LongArray(0))
        val renumbered = GapScript(
            listOf(1_000_080.0),
            null,
            gap.cutoff(1_000_080.0),
            sample = compact,
        )
        val peer = GapScript(
            listOf(1_000_050.0),
            MinimizeResult.BestFound(Sample(BooleanArray(2), LongArray(0)), 1_000_050.0,
                TerminationReason.SearchExhausted),
            Double.POSITIVE_INFINITY,
            sample = Sample(BooleanArray(2), LongArray(0)),
            exhaustion = 1_000_050.0,
        )
        val workers = listOf(
            trackingWorker("renumbered", 0, renumbered.inSourceOrder(scope)).also { it.optimalityGap = gap },
            trackingWorker("peer", 1, peer).also { it.optimalityGap = gap },
        )

        val result = assertIs<MinimizeResult.Optimal>(
            Portfolio.thompson(workers, seed = 0, reseedStaleThreshold = 0).also {
                it.runTimeSource = TestTimeSource()
            }.use { it.minimize(ExecutionControl.Never) },
        )

        assertEquals(1_000_050.0, result.objective)
        assertEquals(999_980.0, result.gapBound)
    }

    private fun run(
        arm: ResumableSearch,
        stop: ExecutionControl,
        bounds: SharedObjectiveBound? = null,
        exactObjective: LinearObjective? = null,
        tolerance: OptimalityGap? = gap,
    ): MinimizeResult {
        val worker = trackingWorker("gap", 0, arm).also {
            it.optimalityGap = tolerance
            if (bounds != null) it.sharedPools = SharedPools(null, null, bounds)
        }
        return Portfolio.thompson(listOf(worker), seed = 0, reseedStaleThreshold = 0).also {
            it.runTimeSource = TestTimeSource()
            it.exactLinearObjective = exactObjective
        }.use { it.minimize(stop) }
    }

    // Publishes each scripted incumbent on its own slice, then ends with the terminal, if any.
    private class GapScript(
        private val incumbents: List<Double>,
        private val terminal: MinimizeResult?,
        override val gapFloor: Double,
        private val sample: Sample = EMPTY,
        private val exhaustion: Double = gapFloor,
        private val onSlice: () -> Unit = {},
    ) : SlicedSearch(), GapBoundedSearch {
        override val appliedOptimalityGap: Boolean get() = gapFloor.isFinite()
        override val exhaustionBound: Double
            get() = if (sliceCount > incumbents.size) exhaustion else Double.NEGATIVE_INFINITY
        override val work: Long get() = sliceCount.toLong()

        override fun advance(slice: Slice): MinimizeResult? {
            onSlice()
            if (sliceCount > incumbents.size) return terminal
            slice.publish(incumbents[sliceCount - 1], sample)
            return null
        }
    }

    private companion object {
        val EMPTY = Sample(BooleanArray(0), LongArray(0))
    }
}
