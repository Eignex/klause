package com.eignex.klause.solver.pipeline

import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.lp.SourceLpBudget
import com.eignex.klause.lp.SourceLpFunding
import com.eignex.klause.lp.engine.LpDirectionalGain
import com.eignex.klause.lp.engine.LpProbeDecline
import com.eignex.klause.lp.engine.LpProbeFirstChild
import com.eignex.klause.lp.engine.LpProbeGainSample
import com.eignex.klause.lp.engine.LpProbeMetrics
import com.eignex.klause.solver.evidence.SourceClaim
import com.eignex.klause.solver.evidence.SourceCondition
import com.eignex.klause.solver.evidence.SourceCoordinate
import com.eignex.klause.solver.evidence.SourceDerivation
import com.eignex.klause.solver.evidence.SourceEvidence
import com.eignex.klause.solver.evidence.SourceObjective
import com.eignex.klause.solver.evidence.SourceRevision
import com.eignex.klause.solver.evidence.SourceScope
import com.eignex.klause.solver.evidence.SourceValue
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertNull

class LinearReliabilityBranchingTest {
    private val half = BigFraction.ofLong(2).reciprocal()
    private val candidates = List(2) { SourceCoordinate(SourceCoordinate.Kind.Integer, it) to half }
    private val low = LpDirectionalGain(1.0, 1.0)
    private val high = LpDirectionalGain(3.0, 3.0)
    private val scope = SourceScope(SourceRevision("branches", "exact"),
        objective = SourceObjective("cost", ObjectiveSense.MINIMIZE))

    private fun policy(ordinaryWork: Long = 8_000_000L, checkedReference: Boolean = true): LinearReliabilityBranching {
        val funding = SourceLpFunding(20_000_000L, 100_000_000L).also {
            it.charge(ordinaryWork)
            it.grant(10_000_000L)
        }
        return LinearReliabilityBranching(scope, SourceLpBudget(funding = funding), funding,
            ExecutionControl.Never) { _, _ -> }.also { policy ->
            if (checkedReference) {
                policy.beginObservation()
                observeChild(policy, candidates[0], upper = true, 1L)
            }
        }
    }

    private val probe: LinearDirectionalProbe = { wanted, _, _, _, report ->
        report(LpProbeMetrics(32L, 32L, wanted.size * 2))
        wanted.map { (coordinate, _) -> if (coordinate.id == 0) low else high }
    }

    @Test
    fun `an exhausted cold bootstrap should wait for checked history before retry`() {
        val policy = policy(checkedReference = false)
        var attempts = 0
        val recorded: LinearDirectionalProbe = { _, _, _, _, report ->
            attempts++
            report(LpProbeMetrics(32L, 32L, 0, LpProbeDecline.ALLOWANCE))
            null
        }
        policy.beginObservation()
        policy.recommend(candidates, recorded)
        policy.beginObservation()
        policy.recommend(candidates, recorded)
        assertEquals(1, attempts)
        observeChild(policy, candidates[0], upper = true, 1L)
        policy.beginObservation()

        policy.recommend(candidates, recorded)

        assertEquals(2, attempts)
    }

    @Test
    fun `a declined probe should charge its reported allocation and keep its work debit`() {
        val ordinaryWork = 8_000_000L
        val funding = SourceLpFunding(20_000_000L, 100_000_000L).also {
            it.charge(ordinaryWork)
            it.grant(10_000_000L)
        }
        val observations = mutableMapOf<String, Long>()
        val policy = LinearReliabilityBranching(scope, SourceLpBudget(funding = funding), funding,
            ExecutionControl.Never) { stage, value -> observations[stage] = (observations[stage] ?: 0L) + value }
        val declined: LinearDirectionalProbe = { _, _, _, _, report ->
            report(LpProbeMetrics(100L, 32L, 0, LpProbeDecline.ALLOWANCE,
                allocationMeasuredWork = 100L, measuredAllocation = 640L))
            null
        }
        policy.beginObservation()

        policy.recommend(candidates, declined)

        val chargedWork = checkNotNull(observations["ProbeChargedColdPair"])
        val chargedAllocation = checkNotNull(observations["ProbeAllocation"])
        assertEquals(640L + 32L * (chargedWork - 100L), chargedAllocation)
        assertEquals(chargedWork, funding.spent - ordinaryWork - checkNotNull(observations["PolicyWork"]))
    }

    @Test
    fun `a completed probe should need corroboration from another parent before changing the split`() {
        val policy = policy()

        policy.beginObservation()
        assertNull(policy.recommend(candidates, probe))
        assertNull(policy.recommend(candidates, probe))
        policy.beginObservation()

        assertEquals(candidates[1], policy.recommend(candidates, probe)?.candidate)
    }

    @Test
    fun `a challenger pair should survive the source order probe exhausting its work`() {
        val policy = policy()
        val partial: LinearDirectionalProbe = { wanted, _, _, _, report ->
            val gain = if (wanted.first() == candidates[1]) high else low
            report(LpProbeMetrics(32L, 32L, 2, gainSample = LpProbeGainSample(0, gain, checked = false)))
            report(LpProbeMetrics(32L, 8_192L, 0, LpProbeDecline.ALLOWANCE))
            null
        }
        val baselineOnly: LinearDirectionalProbe = { wanted, _, _, _, report ->
            report(LpProbeMetrics(32L, 32L, 2))
            listOf(low).takeIf { wanted == listOf(candidates[0]) }
        }
        policy.beginObservation()
        assertNull(policy.recommend(candidates, partial))
        policy.beginObservation()
        assertNull(policy.recommend(candidates, probe))
        policy.beginObservation()

        assertEquals(candidates[1], policy.recommend(candidates, baselineOnly)?.candidate)
    }

    @Test
    fun `a probe without a completed gain pair should keep later proposals on fallback`() {
        val policy = policy()
        var attempts = 0
        val exhausted: LinearDirectionalProbe = { _, _, _, _, report ->
            attempts++
            report(LpProbeMetrics(32L, 8_192L, 1, LpProbeDecline.ALLOWANCE))
            null
        }

        repeat(2) {
            policy.beginObservation()
            assertNull(policy.recommend(candidates, exhausted))
        }

        assertEquals(1, attempts)
    }

    @Test
    fun `a checked missing direction should take the grant before a history backed pair`() {
        val policy = policy()
        val challenger = candidates[1]
        repeat(2) {
            policy.beginObservation()
            observeChild(policy, challenger, upper = true, 3L)
        }
        observeChild(policy, challenger, upper = false, 3L)
        policy.beginObservation()
        var pairStarted = false
        var sideStarted = false
        val pair: LinearDirectionalProbe = { _, _, _, _, _ ->
            pairStarted = true
            null
        }
        val side: LinearSideProbe = { candidate, upper, _, _, report ->
            assertEquals(challenger, candidate)
            assertFalse(upper)
            sideStarted = true
            report(LpProbeMetrics(32L, 32L, 1))
            3.0
        }

        policy.recommend(candidates, pair, side)

        assertEquals(true, sideStarted)
        assertFalse(pairStarted)
    }

    @Test
    fun `a distinct probe can corroborate a checked missing direction`() {
        val policy = policy()
        val baseline = candidates[0]
        val challenger = candidates[1]
        repeat(2) {
            policy.beginObservation()
            observeChild(policy, baseline, upper = true, 1L)
            observeChild(policy, baseline, upper = false, 1L)
            observeChild(policy, challenger, upper = true, 3L)
        }
        val exhausted: LinearDirectionalProbe = { _, _, _, _, report ->
            report(LpProbeMetrics(32L, 8_192L, 1, LpProbeDecline.ALLOWANCE))
            null
        }
        var attempts = 0
        val single: LinearSideProbe = { candidate, upper, _, _, report ->
            assertEquals(challenger, candidate)
            assertFalse(upper)
            report(LpProbeMetrics(32L, 32L, 1))
            attempts++
            3.0
        }

        assertNull(policy.recommend(candidates, exhausted, single))
        policy.beginObservation()
        assertNull(policy.recommend(candidates, exhausted, single))
        observeChild(policy, challenger, upper = false, 3L)
        assertNull(policy.recommend(candidates, exhausted, single))
        assertEquals(0, attempts)
        policy.beginObservation()

        val advice = assertNotNull(policy.recommend(candidates, exhausted, single))
        assertEquals(challenger, advice.candidate)
        assertEquals(true, advice.fromSideProbe)
        assertEquals(1, attempts)
    }

    @Test
    fun `a missing side probe should measure the challenger with the strongest checked gains`() {
        val policy = policy()
        val baseline = candidates[0]
        val balanced = candidates[1]
        val challenger = SourceCoordinate(SourceCoordinate.Kind.Integer, 2) to half * half
        val ranked = candidates + challenger
        val exhausted: LinearDirectionalProbe = { _, _, _, _, report ->
            report(LpProbeMetrics(32L, 8_192L, 0, LpProbeDecline.ALLOWANCE))
            null
        }
        policy.beginObservation()
        policy.recommend(ranked, exhausted)
        repeat(2) {
            policy.beginObservation()
            observeChild(policy, baseline, upper = true, 1L)
            observeChild(policy, baseline, upper = false, 1L)
            observeChild(policy, balanced, upper = true, 1L)
            observeChild(policy, challenger, upper = true, 12L)
        }
        observeChild(policy, balanced, upper = false, 1L)
        observeChild(policy, challenger, upper = false, 4L)
        policy.beginObservation()
        val side: LinearSideProbe = { candidate, _, _, _, report ->
            assertEquals(challenger, candidate)
            report(LpProbeMetrics(32L, 32L, 1))
            4.0
        }

        assertEquals(challenger, policy.recommend(ranked, exhausted, side)?.candidate)
    }

    @Test
    fun `a current reference pair can compare a reliable challenger without reference history`() {
        val policy = policy()
        val baseline = candidates[0]
        val challenger = candidates[1]
        val exhausted: LinearDirectionalProbe = { _, _, _, _, report ->
            report(LpProbeMetrics(32L, 8_192L, 0, LpProbeDecline.ALLOWANCE))
            null
        }
        policy.beginObservation()
        policy.recommend(candidates, exhausted)
        repeat(2) {
            policy.beginObservation()
            observeChild(policy, challenger, upper = true, 3L)
            observeChild(policy, challenger, upper = false, 3L)
        }
        policy.beginObservation()
        val reference: LinearDirectionalProbe = { wanted, _, _, _, report ->
            assertEquals(listOf(baseline), wanted)
            report(LpProbeMetrics(32L, 32L, 2))
            listOf(low)
        }

        assertEquals(challenger, policy.recommend(candidates, reference)?.candidate)
    }

    @Test
    fun `a costly first child stop should defer an underfunded reference pair`() {
        val policy = policy()
        val challenger = candidates[1]
        val exhausted: LinearDirectionalProbe = { _, _, _, _, report ->
            report(LpProbeMetrics(20_000L, 80_000L, 0, LpProbeDecline.ALLOWANCE))
            null
        }
        policy.beginObservation()
        policy.recommend(candidates, exhausted)
        repeat(2) {
            policy.beginObservation()
            observeChild(policy, challenger, upper = true, 3L)
            observeChild(policy, challenger, upper = false, 3L)
        }
        policy.beginObservation()
        var started = false
        val reference: LinearDirectionalProbe = { _, _, _, _, _ ->
            started = true
            null
        }

        policy.recommend(candidates, reference)

        assertFalse(started)
    }

    @Test
    fun `a checked challenger should guide a cold source order alternative after probe exhaustion`() {
        val policy = policy(checkedReference = false)
        val baseline = candidates[0]
        val challenger = candidates[1]
        val exhausted: LinearDirectionalProbe = { _, _, _, _, report ->
            report(LpProbeMetrics(32L, 8_192L, 0, LpProbeDecline.ALLOWANCE))
            null
        }
        policy.beginObservation()
        observeChild(policy, challenger, upper = true, 3L)
        policy.recommend(candidates, exhausted)
        repeat(2) {
            policy.beginObservation()
            observeChild(policy, challenger, upper = true, 3L)
            observeChild(policy, challenger, upper = false, 3L)
        }
        val reference: LinearDirectionalProbe = { wanted, _, _, _, report ->
            assertEquals(listOf(baseline), wanted)
            report(LpProbeMetrics(32L, 32L, 2))
            listOf(low)
        }

        policy.beginObservation()
        val advice = assertNotNull(policy.recommend(candidates, reference))
        assertEquals(challenger, advice.candidate)
        observeChild(policy, baseline, upper = true, 1L)

        assertEquals(challenger, policy.recommend(candidates, reference)?.candidate)
    }

    @Test
    fun `a slower checked pair should keep source order when it gains less per funded work`() {
        val policy = policy(checkedReference = false)
        repeat(2) {
            policy.beginObservation()
            observeChild(policy, candidates[0], upper = true, 2L, work = 10L)
            observeChild(policy, candidates[0], upper = false, 2L, work = 10L)
            observeChild(policy, candidates[1], upper = true, 3L, work = 20L)
            observeChild(policy, candidates[1], upper = false, 3L, work = 20L)
        }

        assertNull(policy.recommend(candidates, probe = null))
    }

    @Test
    fun `a cold source order split should remain when a checked challenger has one sided gain`() {
        val policy = policy(checkedReference = false)
        val challenger = candidates[1]
        val exhausted: LinearDirectionalProbe = { _, _, _, _, report ->
            report(LpProbeMetrics(32L, 8_192L, 0, LpProbeDecline.ALLOWANCE))
            null
        }
        policy.beginObservation()
        observeChild(policy, challenger, upper = true, 0L)
        policy.recommend(candidates, exhausted)
        repeat(2) {
            policy.beginObservation()
            observeChild(policy, challenger, upper = true, 0L)
            observeChild(policy, challenger, upper = false, 3L)
        }
        policy.beginObservation()

        assertNull(policy.recommend(candidates, exhausted))
    }

    private fun observeChild(
        policy: LinearReliabilityBranching, candidate: LinearFractionalCoordinate, upper: Boolean, value: Long,
        parent: LinearReliabilityBranching.Parent? = null, work: Long = 1L,
    ) {
        val coordinate = candidate.first
        val provenance = parent ?: assertNotNull(policy.parent(candidate, bound(coordinate, upper, 0L, scope.condition),
            scope.condition))
        val condition = scope.condition.bound(coordinate, BigFraction.ofLong(if (upper) 0L else 1L), upper)
        policy.observeChild(provenance, upper, bound(coordinate, upper, value, condition), condition, work)
    }

    private fun bound(coordinate: SourceCoordinate, upper: Boolean, value: Long,
        condition: SourceCondition): SourceEvidence =
        SourceEvidence(
            scope.copy(condition = condition), SourceClaim.Bound(SourceValue.Rational(BigFraction.ofLong(value))),
            SourceDerivation.Assumption(coordinate, upper),
        )

    private val exhaustedSibling: LinearDirectionalProbe = { _, _, _, _, report ->
        report(LpProbeMetrics(32L, 32L, 1))
        report(LpProbeMetrics(32L, 32L, 0, LpProbeDecline.ALLOWANCE,
            firstChild = LpProbeFirstChild(0, true, 3.0)))
        null
    }

    @Test
    fun `an exhausted sibling should preserve a gain for later checked corroboration`() {
        val policy = policy()
        val baseline = candidates[0]
        val challenger = candidates[1]
        repeat(2) {
            policy.beginObservation()
            observeChild(policy, baseline, upper = true, 1L)
            observeChild(policy, baseline, upper = false, 1L)
            observeChild(policy, challenger, upper = false, 3L)
        }
        policy.beginObservation()
        assertNull(policy.recommend(candidates, exhaustedSibling))
        policy.beginObservation()
        observeChild(policy, challenger, upper = true, 3L)

        val advice = assertNotNull(policy.recommend(candidates, null))
        assertEquals(challenger, advice.candidate)
        assertEquals(true, advice.fromFirstChild)
    }

    @Test
    fun `an ordinary child of the probed parent should not corroborate that probe`() {
        val policy = policy()
        val baseline = candidates[0]
        val challenger = candidates[1]
        repeat(2) {
            policy.beginObservation()
            observeChild(policy, baseline, upper = true, 1L)
            observeChild(policy, baseline, upper = false, 1L)
            observeChild(policy, challenger, upper = false, 3L)
        }
        policy.beginObservation()
        val parent = assertNotNull(policy.parent(challenger,
            bound(challenger.first, true, 0L, scope.condition), scope.condition))
        assertNull(policy.recommend(candidates, exhaustedSibling))
        policy.beginObservation()
        observeChild(policy, challenger, upper = true, 3L, parent = parent)

        assertNull(policy.recommend(candidates, null))
    }

    @Test
    fun `a paid pair should leave an unfunded second pair unstarted`() {
        val policy = policy()
        var attemptedSecond = false
        val reportFirst: LinearDirectionalProbe = { _, _, stop, _, report ->
            report(LpProbeMetrics(32L, 70_000L, 2, gainSample = LpProbeGainSample(0, high, checked = false)))
            attemptedSecond = !stop()
            report(LpProbeMetrics(0L, 0L, 0, LpProbeDecline.CANCELLED))
            null
        }
        policy.beginObservation()

        policy.recommend(candidates, reportFirst)

        assertFalse(attemptedSecond)
    }

    @Test
    fun `an unaffordable second pair should defer another two candidate probe`() {
        val policy = policy()
        var attempts = 0
        val reportFirst: LinearDirectionalProbe = { _, _, stop, _, report ->
            attempts++
            report(LpProbeMetrics(32L, 70_000L, 2, gainSample = LpProbeGainSample(0, high, checked = false)))
            if (stop()) report(LpProbeMetrics(0L, 0L, 0, LpProbeDecline.CANCELLED))
            null
        }
        policy.beginObservation()
        policy.recommend(candidates, reportFirst)
        policy.beginObservation()

        policy.recommend(candidates, reportFirst)

        assertEquals(1, attempts)
    }

    @Test
    fun `a checked complementary pair should guide an unpriced source order split`() {
        for (checked in listOf(false, true)) {
            val policy = policy()
            val onePair: LinearDirectionalProbe = { _, _, _, _, report ->
                report(LpProbeMetrics(32L, 70_000L, 2, gainSample = LpProbeGainSample(0, high, checked)))
                report(LpProbeMetrics(0L, 0L, 0, LpProbeDecline.CANCELLED))
                null
            }
            policy.beginObservation()

            val advice = policy.recommend(candidates, onePair)

            assertEquals(candidates[1].takeIf { checked }, advice?.candidate)
        }
    }

    @Test
    fun `a funded checked challenger reserves its two exhaustive children`() {
        val policy = policy()
        policy.beginObservation()
        val challenger = candidates[1]
        val funded: LinearDirectionalProbe = { wanted, work, _, _, report ->
            assertEquals(listOf(challenger), wanted)
            assertEquals(130_048L, work)
            report(LpProbeMetrics(32L, 32L, 2, gainSample = LpProbeGainSample(0, high, checked = true)))
            listOf(high)
        }

        val recommendation = assertNotNull(policy.recommend(candidates, funded, checkedPairs = true))

        assertEquals(challenger, recommendation.candidate)
        assertEquals(true, recommendation.fromScopedProbePair)
    }

    @Test
    fun `a checked reference should admit a challenger after a partial pair probe`() {
        val policy = policy()
        val baseline = candidates[0]
        val challenger = candidates[1]
        val partial: LinearDirectionalProbe = { _, _, _, _, report ->
            report(LpProbeMetrics(32L, 70_000L, 2, gainSample = LpProbeGainSample(0, high, checked = false)))
            report(LpProbeMetrics(0L, 0L, 0, LpProbeDecline.CANCELLED))
            null
        }
        policy.beginObservation()
        policy.recommend(candidates, partial)
        repeat(2) {
            policy.beginObservation()
            observeChild(policy, baseline, upper = true, 1L)
            observeChild(policy, baseline, upper = false, 1L)
        }
        policy.beginObservation()

        val advice = policy.recommend(candidates, probe)

        assertEquals(challenger, advice?.candidate)
    }

    @Test
    fun `a new invocation should keep source order until ordinary work can fund a probe`() {
        val policy = policy(ordinaryWork = 0L)
        var attempts = 0
        val observe: LinearDirectionalProbe = { _, _, _, _, _ ->
            attempts++
            null
        }

        policy.beginObservation()
        assertNull(policy.recommend(candidates, observe))

        assertEquals(0, attempts)
    }
}
