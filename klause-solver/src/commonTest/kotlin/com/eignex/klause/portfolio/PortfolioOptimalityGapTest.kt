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
    fun `exact floor should close only when exact objective matches without gap scoping`() {
        val cases = listOf(
            Triple(2.0, LinearObjective(constant = 2L), Double.POSITIVE_INFINITY) to true,
            Triple(
                9_007_199_254_740_992.0,
                LinearObjective(constant = 9_007_199_254_740_993L),
                Double.POSITIVE_INFINITY,
            ) to
                false,
            Triple(2.0, null, Double.POSITIVE_INFINITY) to false,
            Triple(2.0, LinearObjective(constant = 2L), 1.0) to false,
        )
        for ((spec, closes) in cases) {
            val (value, objective, floor) = spec
            val bounds = SharedObjectiveBound()
            val arm = GapScript(listOf(value), null, floor) { bounds.publish(value) }
            val result = run(arm, ExecutionControl { arm.sliceCount >= 4 }, bounds, objective, null)
            if (closes) assertIs<MinimizeResult.Optimal>(result) else assertIs<MinimizeResult.BestFound>(result)
        }
    }

    @Test
    fun `own search exhaustion under optimality gap should close with its proven bound`() {
        val ahead = GapScript(
            listOf(1_000_100.0),
            MinimizeResult.BestFound(EMPTY, 1_000_050.0, TerminationReason.SearchExhausted),
            gap.cutoff(1_000_050.0),
        )
        val aheadResult = assertIs<MinimizeResult.Optimal>(run(ahead, ExecutionControl.Never))
        assertEquals(1_000_050.0, aheadResult.objective)
        assertEquals(999_950.0, aheadResult.gapBound)
    }

    @Test
    fun `published shared bound within optimality gap should close as optimal`() {
        val bounds = SharedObjectiveBound()
        val within = GapScript(listOf(1_000_050.0), null, Double.POSITIVE_INFINITY) { bounds.publish(999_990.0) }
        assertEquals(999_990.0, assertIs<MinimizeResult.Optimal>(run(within, ExecutionControl.Never, bounds)).gapBound)
    }

    @Test
    fun `unpublished gap bound should keep search best found`() {
        val unpublished = GapScript(listOf(1_000_050.0), null, Double.POSITIVE_INFINITY)
        assertIs<MinimizeResult.BestFound>(
            run(unpublished, ExecutionControl { unpublished.sliceCount >= 4 }, SharedObjectiveBound()),
        )
    }

    @Test
    fun `a renumbered arm should preserve its gap floor`() {
        val scope = NumberedBooleanScope(
            checkNotNull(BooleanSourceLayout.Builder(2).apply { include(1) }.build()),
            Assumptions.None,
        )
        val compact = Sample(BooleanArray(1), LongArray(0))
        val bounds = SharedObjectiveBound()
        val inner = GapScript(listOf(2.0), null, 1.0, sample = compact) { bounds.publish(2.0) }
        assertIs<MinimizeResult.BestFound>(
            run(
                inner.inSourceOrder(scope),
                ExecutionControl { inner.sliceCount >= 4 },
                bounds,
                LinearObjective(constant = 2L),
                null,
            ),
        )
    }

    @Test
    fun `a renumbered arm gap floor should cap a peer arm exhaustion bound`() {
        val scope = NumberedBooleanScope(
            checkNotNull(BooleanSourceLayout.Builder(2).apply { include(1) }.build()),
            Assumptions.None,
        )
        val compact = Sample(BooleanArray(1), LongArray(0))
        val renumbered = GapScript(listOf(1_000_080.0), null, gap.cutoff(1_000_080.0), sample = compact)
        val peerSample = Sample(BooleanArray(2), LongArray(0))
        val peer = GapScript(
            listOf(1_000_050.0),
            MinimizeResult.BestFound(peerSample, 1_000_050.0, TerminationReason.SearchExhausted),
            Double.POSITIVE_INFINITY, sample = peerSample, exhaustion = 1_000_050.0,
        )
        val workers = listOf(
            trackingWorker("renumbered", 0, renumbered.inSourceOrder(scope)).also { it.optimalityGap = gap },
            trackingWorker("peer", 1, peer).also { it.optimalityGap = gap },
        )
        val result = assertIs<MinimizeResult.Optimal>(
            Portfolio.thompson(workers, seed = 0, reseedStaleThreshold = 0)
                .also { it.runTimeSource = TestTimeSource() }.use { it.minimize() },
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
