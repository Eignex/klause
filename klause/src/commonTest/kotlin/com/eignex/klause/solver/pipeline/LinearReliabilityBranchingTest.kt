package com.eignex.klause.solver.pipeline

import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.lp.SourceLpBudget
import com.eignex.klause.lp.SourceLpFunding
import com.eignex.klause.lp.engine.LpDirectionalGain
import com.eignex.klause.lp.engine.LpProbeDecline
import com.eignex.klause.lp.engine.LpProbeGainSample
import com.eignex.klause.lp.engine.LpProbeMetrics
import com.eignex.klause.solver.evidence.SourceCoordinate
import com.eignex.klause.solver.evidence.SourceObjective
import com.eignex.klause.solver.evidence.SourceRevision
import com.eignex.klause.solver.evidence.SourceScope
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNull

class LinearReliabilityBranchingTest {
    private val half = BigFraction.ofLong(2).reciprocal()
    private val candidates = List(2) { SourceCoordinate(SourceCoordinate.Kind.Integer, it) to half }
    private val low = LpDirectionalGain(1.0, 1.0)
    private val high = LpDirectionalGain(3.0, 3.0)

    private fun policy(ordinaryWork: Long = 8_000_000L): LinearReliabilityBranching {
        val scope = SourceScope(SourceRevision("branches", "exact"),
            objective = SourceObjective("cost", ObjectiveSense.MINIMIZE))
        val funding = SourceLpFunding(20_000_000L, 100_000_000L).also {
            it.charge(ordinaryWork)
            it.grant(10_000_000L)
        }
        return LinearReliabilityBranching(scope, SourceLpBudget(funding = funding), funding,
            ExecutionControl.Never) { _, _ -> }
    }

    private val probe: LinearDirectionalProbe = { wanted, _, _, report ->
        report(LpProbeMetrics(32L, 32L, wanted.size * 2))
        wanted.map { (coordinate, _) -> if (coordinate.id == 0) low else high }
    }

    @Test
    fun `a completed probe should need corroboration from another parent before changing the split`() {
        val policy = policy()

        policy.beginObservation()
        assertNull(policy.recommend(candidates, probe))
        assertNull(policy.recommend(candidates, probe))
        policy.beginObservation()

        assertEquals(candidates[1], policy.recommend(candidates, probe))
    }

    @Test
    fun `a completed pair should survive another candidate exhausting its probe work`() {
        val policy = policy()
        val partial: LinearDirectionalProbe = { _, _, _, report ->
            report(LpProbeMetrics(32L, 32L, 2, gainSample = LpProbeGainSample(0, low)))
            report(LpProbeMetrics(32L, 8_192L, 0, LpProbeDecline.ALLOWANCE))
            null
        }
        val challengerOnly: LinearDirectionalProbe = { wanted, _, _, report ->
            report(LpProbeMetrics(32L, 32L, 2))
            listOf(high).takeIf { wanted == listOf(candidates[1]) }
        }
        policy.beginObservation()
        assertNull(policy.recommend(candidates, partial))
        policy.beginObservation()
        assertNull(policy.recommend(candidates, probe))
        policy.beginObservation()

        assertEquals(candidates[1], policy.recommend(candidates, challengerOnly))
    }

    @Test
    fun `a cold batch that cannot complete one child should keep later cold pairs on fallback`() {
        val policy = policy()
        var attempts = 0
        val exhausted: LinearDirectionalProbe = { _, _, _, report ->
            attempts++
            report(LpProbeMetrics(32L, 8_192L, 0, LpProbeDecline.ALLOWANCE))
            null
        }

        repeat(2) {
            policy.beginObservation()
            assertNull(policy.recommend(candidates, exhausted))
        }

        assertEquals(1, attempts)
    }

    @Test
    fun `a new invocation should keep source order until ordinary work can fund a probe`() {
        val policy = policy(ordinaryWork = 0L)
        var attempts = 0
        val observe: LinearDirectionalProbe = { _, _, _, _ ->
            attempts++
            null
        }

        policy.beginObservation()
        assertNull(policy.recommend(candidates, observe))

        assertEquals(0, attempts)
    }
}
