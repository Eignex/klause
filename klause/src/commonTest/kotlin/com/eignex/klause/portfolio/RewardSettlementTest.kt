package com.eignex.klause.portfolio

import com.eignex.klause.stats.LocalSearchStats
import com.eignex.klause.stats.SolveStats
import com.eignex.kumulant.bandit.UnivariateBandit
import kotlin.random.Random
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue
import kotlin.time.Duration.Companion.milliseconds
import kotlin.time.TestTimeSource

class RewardSettlementTest {
    private val limits = SliceLimits(1_000, 10_000, 1_000, 10_000, 2.0)
    private val mixedLimits = SliceLimits(2_000, 10_000, 5_000, 150_000, 2.0, probeMillis = 300, probeWork = 1_250)
    private val lsArms = List(2) { SchedulingArm(ArmFamily.LocalSearch, COUNTED_SIGNALS) }

    private fun timedScheduler(
        arms: List<SchedulingArm>,
        clock: TestTimeSource,
        sliceLimits: SliceLimits = limits,
        workScheduled: Boolean = false,
        bandit: UnivariateBandit = fixedBandit(arms.size, 0),
        hasResumableSearch: Boolean = true,
    ): PortfolioScheduler {
        val snap = Array(arms.size) { ArmSnapshot(preparationPending = false, hasResumableSearch = hasResumableSearch) }
        val roster = SchedulingRoster(arms, snap, BooleanArray(arms.size), BooleanArray(arms.size))
        return PortfolioScheduler(roster, SchedulerSettings(sliceLimits, clock, 1, workScheduled), bandit)
    }

    private fun PortfolioScheduler.timedTurn(
        clock: TestTimeSource,
        arm: Int? = null,
        millis: Long? = null,
        work: Long? = null,
        newSearch: Boolean? = null,
        stats: SolveStats? = null,
        creditSignal: Signal? = null,
        creditAmount: Double = 1.0,
        finishTurn: Boolean = true,
    ): Pair<PortfolioClaim, SegmentSettlement> {
        val claim = checkNotNull(if (arm == null) claim(0) else claim(0) { it == arm })
        clock += (millis ?: claim.sliceMillis).milliseconds
        if (creditSignal != null) credit(claim.arm, creditSignal, creditAmount)
        val result = settle(SegmentOutcome(claim, newSearch ?: claim.probing, work ?: claim.sliceWork, null), stats)
        if (finishTurn) finish(claim, claim.started.elapsedNow().inWholeNanoseconds)
        return claim to result
    }

    @Test
    fun `a full timed turn should weigh more than a brief work limited turn`() {
        val clock = TestTimeSource()
        val bandit = DiscountedThompson(2, Random(0), 200.0)
        val scheduler = timedScheduler(lsArms, clock, bandit = bandit, hasResumableSearch = false)
        val (slow, _) = scheduler.timedTurn(clock, millis = 1_000, work = 30, newSearch = true)
        val (fast, _) = scheduler.timedTurn(clock, millis = 100, newSearch = true, finishTurn = false)
        val failures = checkNotNull((bandit.exportState() as DiscountedThompsonState).failures)
        assertTrue(failures[slow.arm] > failures[fast.arm])
    }

    @Test
    fun `a quick local search turn should limit time offered to a slower peer`() {
        val clock1 = TestTimeSource()
        val s1 = timedScheduler(lsArms, clock1, bandit = fixedBandit(2, 1), hasResumableSearch = false)
        repeat(2) { s1.timedTurn(clock1, millis = 1_000, work = 30, newSearch = true) }
        val (fast, _) = s1.timedTurn(clock1, arm = 0, millis = 100, newSearch = false)
        val slow = checkNotNull(s1.claim(0) { it == 1 })
        assertTrue(slow.sliceMillis < fast.sliceMillis * limits.growth && slow.sliceWork > fast.sliceWork)
    }

    @Test
    fun `a quick local search turn should cap the slice offered to the least served peer`() {
        val clock2 = TestTimeSource()
        val s2 = timedScheduler(lsArms, clock2, hasResumableSearch = false)
        repeat(2) { s2.timedTurn(clock2, millis = 1_000, work = 30, newSearch = true) }
        s2.timedTurn(clock2, work = 30, newSearch = false)
        assertTrue(checkNotNull(s2.claim(0)).sliceMillis <= limits.probeMillis)
    }

    @Test
    fun `only the closest challenger should earn a longer turn without shared credit`() {
        val contenders = List(3) { SchedulingArm(ArmFamily.LocalSearch, COUNTED_SIGNALS) }
        val durations = listOf(100.0, 75.0, 50.0).map { lastViolation ->
            val clock = TestTimeSource()
            val scheduler = timedScheduler(contenders, clock, bandit = fixedBandit(3, 2))
            val sequence = listOf(0 to 10.0, 1 to 65.0, 2 to 100.0, 0 to 10.0, 0 to 10.0, 2 to lastViolation)
            for ((arm, violation) in sequence) {
                val (_, res) = scheduler.timedTurn(
                    clock, arm = arm, work = if (arm == 0) limits.baseWork else 30L,
                    stats = SolveStats(ls = LocalSearchStats(incumbentViolation = violation)),
                )
                assertEquals(0.0, res.reward)
            }
            checkNotNull(scheduler.claim(0)).sliceMillis
        }
        assertEquals(durations.first(), durations[1])
        assertTrue(durations.last() > durations.first())
    }

    @Test
    fun `a walk that halved remaining violation should get one follow up turn`() {
        val clock1 = TestTimeSource()
        val s1 = timedScheduler(lsArms, clock1)
        for ((arm, v) in listOf(0 to 10.0, 1 to 100.0, 0 to 10.0, 0 to 10.0, 1 to 50.0)) {
            s1.timedTurn(
                clock1,
                arm = arm,
                work = 30,
                stats = SolveStats(ls = LocalSearchStats(incumbentViolation = v)),
            )
        }
        val (followUp, _) = s1.timedTurn(
            clock1, work = 30, newSearch = false, stats = SolveStats(ls = LocalSearchStats(incumbentViolation = 50.0)),
        )
        assertEquals(1, followUp.arm)
        assertEquals(0, checkNotNull(s1.claim(0)).arm)
    }

    @Test
    fun `a walk that halved remaining violation should respect faster peer elapsed time`() {
        val clock2 = TestTimeSource()
        val s2 = timedScheduler(lsArms, clock2, bandit = fixedBandit(2, 1))
        var fastMillis = 0L
        for ((arm, v) in listOf(0 to 10.0, 1 to 100.0, 0 to 10.0, 0 to 10.0, 1 to 1.0)) {
            val (c, _) = s2.timedTurn(
                clock2, arm = arm, work = if (arm == 0) limits.baseWork else 30L,
                stats = SolveStats(ls = LocalSearchStats(incumbentViolation = v)),
            )
            if (arm == 0) fastMillis += c.sliceMillis
        }
        assertTrue(checkNotNull(s2.claim(0)).sliceMillis <= fastMillis)
    }

    @Test
    fun `reproducible rewards and observations should ignore the clock`() {
        val states = listOf(10L, 1_000L).map { duration ->
            val clock = TestTimeSource()
            val bandit = DiscountedThompson(2, Random(0), 200.0)
            val scheduler =
                timedScheduler(lsArms, clock, workScheduled = true, bandit = bandit, hasResumableSearch = false)
            repeat(2) { turn ->
                scheduler.timedTurn(
                    clock, millis = if (turn == 0) 100L else duration, newSearch = true,
                    creditSignal = Signal.Violation, creditAmount = 0.5,
                )
            }
            bandit.exportState()
        }
        assertEquals(states.first(), states.last())
    }

    @Test
    fun `single local search or lns arm should be bounded when stalled and earn grown turn when productive`() {
        for (family in listOf(ArmFamily.LocalSearch, ArmFamily.Lns)) {
            for (productive in listOf(false, true)) {
                val clock = TestTimeSource()
                val arms =
                    listOf(SchedulingArm(ArmFamily.Backtrack, SEARCH_SIGNALS), SchedulingArm(family, COUNTED_SIGNALS))
                val scheduler = timedScheduler(arms, clock, mixedLimits, bandit = fixedBandit(2, 1))
                scheduler.endFeasibilityCoverage()
                scheduler.startImprovementPhase()
                scheduler.timedTurn(clock, arm = 0, millis = 50, newSearch = true)
                scheduler.timedTurn(
                    clock, arm = 1, millis = 500, work = 100, newSearch = true,
                    creditSignal = if (productive) Signal.Improvement else null,
                )
                scheduler.timedTurn(clock, arm = 0, millis = 50, newSearch = false)
                val next = checkNotNull(scheduler.claim(0) { it == 1 })
                if (productive) {
                    assertTrue(next.sliceMillis > mixedLimits.baseMillis)
                } else {
                    assertEquals(mixedLimits.probeMillis, next.sliceMillis)
                }
            }
        }
    }

    @Test
    fun `a mixed portfolio should score shared improvement signals by elapsed time`() {
        val clock1 = TestTimeSource()
        val mixedArms = listOf(
            SchedulingArm(ArmFamily.Backtrack, SEARCH_SIGNALS),
            SchedulingArm(ArmFamily.LocalSearch, COUNTED_SIGNALS),
        )
        val s1 = timedScheduler(mixedArms, clock1)
        s1.endFeasibilityCoverage()
        s1.startImprovementPhase()
        s1.timedTurn(clock1, arm = 1, millis = 1_000, work = 30, newSearch = true, creditSignal = Signal.Improvement)
        val (_, fastResult) = s1.timedTurn(
            clock1, arm = 0, millis = 100, newSearch = true, creditSignal = Signal.Improvement, finishTurn = false,
        )
        assertTrue(fastResult.reward > 0.5)
    }

    @Test
    fun `a mixed portfolio should weigh backtrack failures by elapsed time when timed`() {
        val mixedArms = listOf(
            SchedulingArm(ArmFamily.Backtrack, SEARCH_SIGNALS),
            SchedulingArm(ArmFamily.LocalSearch, COUNTED_SIGNALS),
        )
        val failures = listOf(50L, mixedLimits.baseMillis).map { duration ->
            val clock2 = TestTimeSource()
            val bandit = DiscountedThompson(2, Random(0), 200.0)
            val s2 = timedScheduler(mixedArms, clock2, mixedLimits, bandit = bandit)
            s2.endFeasibilityCoverage()
            s2.startImprovementPhase()
            val turn = checkNotNull(s2.claim(0) { it == 0 })
            clock2 += duration.milliseconds
            s2.settle(SegmentOutcome(turn, true, turn.fullSliceWork, null), null)
            s2.finish(turn, turn.started.elapsedNow().inWholeNanoseconds)
            checkNotNull((bandit.exportState() as DiscountedThompsonState).failures)[0]
        }
        assertTrue(failures.last() > failures.first())
    }

    @Test
    fun `work scheduled mixed portfolios should ignore the clock for single local search and lns arms`() {
        for (family in listOf(ArmFamily.LocalSearch, ArmFamily.Lns)) {
            val arms =
                listOf(SchedulingArm(ArmFamily.Backtrack, SEARCH_SIGNALS), SchedulingArm(family, COUNTED_SIGNALS))
            val runs = listOf(10L, 2_000L).map { duration ->
                val clock = TestTimeSource()
                val bandit = DiscountedThompson(2, Random(0), 200.0)
                val scheduler = timedScheduler(arms, clock, mixedLimits, workScheduled = true, bandit = bandit)
                scheduler.endFeasibilityCoverage()
                scheduler.startImprovementPhase()
                scheduler.timedTurn(clock, arm = 0, millis = 50, newSearch = true)
                scheduler.timedTurn(clock, arm = 1, millis = duration, work = 100, newSearch = true)
                bandit.exportState() to checkNotNull(scheduler.claim(0) { it == 1 }).sliceMillis
            }
            assertEquals(runs.first(), runs.last())
        }
    }

    @Test
    fun `timed pre incumbent backtrack selection should pick least elapsed peer over least work`() {
        val arms = listOf(
            SchedulingArm(ArmFamily.Backtrack, SEARCH_SIGNALS, backtrackArm = BacktrackArm.SatOptimized),
            SchedulingArm(ArmFamily.Backtrack, SEARCH_SIGNALS, backtrackArm = BacktrackArm.DomWdeg),
            SchedulingArm(ArmFamily.LocalSearch, COUNTED_SIGNALS),
        )
        for (workScheduled in listOf(false, true)) {
            val clock = TestTimeSource()
            val scheduler = timedScheduler(arms, clock, workScheduled = workScheduled, bandit = fixedBandit(3, 1))
            repeat(FAST_START_COMPLETE_PROBES) { turn ->
                scheduler.timedTurn(clock, arm = 0, millis = 20, work = 5_000L, newSearch = turn == 0)
            }
            scheduler.timedTurn(clock, arm = 1, millis = 1_000, work = 100L, newSearch = true)
            scheduler.timedTurn(clock, arm = 2, millis = 1_000, work = 1_000L, newSearch = true)
            assertEquals(if (workScheduled) 1 else 0, checkNotNull(scheduler.claim(0) { it != 2 }).arm)
        }
    }

    @Test
    fun `timed backtrack resumption slice should honor explicit max work caps at or above the default`() {
        val arms = listOf(
            SchedulingArm(ArmFamily.Backtrack, SEARCH_SIGNALS),
            SchedulingArm(ArmFamily.LocalSearch, COUNTED_SIGNALS),
        )
        for (cappedLimits in listOf(
            SliceLimits(2_000, 60_000, 5_000, 200_000L, 1.5, probeMillis = 300, probeWork = 5_000),
            SliceLimits(2_000, 60_000, 5_000, DEFAULT_MAX_SLICE_WORK, 1.5, probeMillis = 300, probeWork = 5_000,
                explicitMaxWork = true),
        )) {
            val clock = TestTimeSource()
            val scheduler = timedScheduler(arms, clock, cappedLimits)
            repeat(FAST_START_COMPLETE_PROBES) { turn ->
                scheduler.timedTurn(clock, arm = 0, millis = 5, work = 5_000L, newSearch = turn == 0)
            }
            scheduler.timedTurn(clock, arm = 1, millis = 50, work = 5_000L, newSearch = true)
            repeat(12) { scheduler.timedTurn(clock, arm = 0, millis = 5, newSearch = false) }
            assertEquals(cappedLimits.maxWork, checkNotNull(scheduler.claim(0) { it == 0 }).sliceWork)
        }
    }
}
