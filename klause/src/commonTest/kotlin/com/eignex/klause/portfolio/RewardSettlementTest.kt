package com.eignex.klause.portfolio

import com.eignex.klause.stats.LocalSearchStats
import com.eignex.klause.stats.SolveStats
import kotlin.random.Random
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue
import kotlin.time.Duration.Companion.milliseconds
import kotlin.time.TestTimeSource

class RewardSettlementTest {
    private val clock = TestTimeSource()
    private val arms = List(2) { SchedulingArm(ArmFamily.LocalSearch, COUNTED_SIGNALS) }
    private val roster = SchedulingRoster(arms, Array(2) { ArmSnapshot(preparationPending = false) },
        BooleanArray(2), BooleanArray(2))
    private val limits = SliceLimits(1_000, 10_000, 1_000, 10_000, 2.0)
    private val timed = SchedulerSettings(limits, clock, lanes = 1, workScheduled = false)

    @Test
    fun `a faster violation reduction should earn more even when it takes more moves`() {
        val scheduler = PortfolioScheduler(roster, timed, fixedBandit(2, 0))
        val slow = checkNotNull(scheduler.claim(0))
        clock += 1_000.milliseconds
        scheduler.credit(slow.arm, Signal.Violation, 0.5)
        scheduler.settle(slow, null, newSearch = true, work = 30, failed = false, initializationCancelled = false)
        scheduler.finish(slow, slow.started.elapsedNow().inWholeNanoseconds)

        val fast = checkNotNull(scheduler.claim(0))
        clock += 100.milliseconds
        scheduler.credit(fast.arm, Signal.Violation, 0.5)
        val result = scheduler.settle(fast, null, newSearch = true, work = fast.sliceWork,
            failed = false, initializationCancelled = false)

        assertTrue(result.reward > 0.5 * 0.5)
    }

    @Test
    fun `a full timed turn should weigh more than a brief work limited turn`() {
        val bandit = DiscountedThompson(2, Random(0), 200.0)
        val scheduler = PortfolioScheduler(roster, timed, bandit)
        val slow = checkNotNull(scheduler.claim(0))
        clock += 1_000.milliseconds
        scheduler.settle(slow, null, newSearch = true, work = 30, failed = false, initializationCancelled = false)
        scheduler.finish(slow, slow.started.elapsedNow().inWholeNanoseconds)

        val fast = checkNotNull(scheduler.claim(0))
        clock += 100.milliseconds
        scheduler.settle(fast, null, newSearch = true, work = fast.sliceWork,
            failed = false, initializationCancelled = false)

        val failures = checkNotNull((bandit.exportState() as DiscountedThompsonState).failures)
        assertTrue(failures[slow.arm] > failures[fast.arm])
    }

    @Test
    fun `a quick local search turn should limit the time offered to a slower peer`() {
        val scheduler = PortfolioScheduler(roster, timed, fixedBandit(2, 1))
        repeat(2) {
            val probe = checkNotNull(scheduler.claim(0))
            clock += 1_000.milliseconds
            scheduler.settle(probe, null, newSearch = true, work = 30, failed = false, initializationCancelled = false)
            scheduler.finish(probe, probe.started.elapsedNow().inWholeNanoseconds)
        }
        val fast = checkNotNull(scheduler.claim(0) { it == 0 })
        clock += 100.milliseconds
        scheduler.settle(fast, null, newSearch = false, work = fast.sliceWork,
            failed = false, initializationCancelled = false)
        scheduler.finish(fast, fast.started.elapsedNow().inWholeNanoseconds)

        val slow = checkNotNull(scheduler.claim(0) { it == 1 })

        assertTrue(slow.sliceMillis < fast.sliceMillis * limits.growth)
        assertTrue(slow.sliceWork > fast.sliceWork)
    }

    @Test
    fun `a grown walk turn should fit the time its least served peer has had`() {
        val scheduler = PortfolioScheduler(roster, timed, fixedBandit(2, 0))
        repeat(2) {
            val probe = checkNotNull(scheduler.claim(0))
            clock += 1_000.milliseconds
            scheduler.settle(probe, null, newSearch = true, work = 30, failed = false, initializationCancelled = false)
            scheduler.finish(probe, probe.started.elapsedNow().inWholeNanoseconds)
        }
        val first = checkNotNull(scheduler.claim(0))
        clock += first.sliceMillis.milliseconds
        scheduler.settle(first, null, newSearch = false, work = 30, failed = false, initializationCancelled = false)
        scheduler.finish(first, first.started.elapsedNow().inWholeNanoseconds)

        val next = checkNotNull(scheduler.claim(0))

        assertTrue(next.sliceMillis <= limits.probeMillis)
    }

    @Test
    fun `only the closest challenger should earn a longer turn without shared credit`() {
        val contenders = List(3) { SchedulingArm(ArmFamily.LocalSearch, COUNTED_SIGNALS) }
        val snapshots = Array(3) { ArmSnapshot(preparationPending = false, hasResumableSearch = true) }
        val walks = SchedulingRoster(contenders, snapshots, BooleanArray(3), BooleanArray(3))
        val durations = listOf(100.0, 75.0, 50.0).map { lastViolation ->
            val scheduler = PortfolioScheduler(walks, timed, fixedBandit(3, 2))
            val turns = listOf(0 to 10.0, 1 to 65.0, 2 to 100.0, 0 to 10.0, 0 to 10.0, 2 to lastViolation)
            for ((arm, violation) in turns) {
                val claim = checkNotNull(scheduler.claim(0) { it == arm })
                clock += claim.sliceMillis.milliseconds
                val stats = SolveStats(ls = LocalSearchStats(incumbentViolation = violation))
                val work = if (arm == 0) limits.baseWork else 30L
                val result = scheduler.settle(claim, stats, newSearch = claim.probing, work = work,
                    failed = false, initializationCancelled = false)
                scheduler.finish(claim, claim.started.elapsedNow().inWholeNanoseconds)
                assertEquals(0.0, result.reward)
            }
            checkNotNull(scheduler.claim(0)).sliceMillis
        }

        assertEquals(durations.first(), durations[1])
        assertTrue(durations.last() > durations.first())
    }

    @Test
    fun `a walk that removed as much violation as remains should get one follow up turn`() {
        val snapshots = Array(2) { ArmSnapshot(preparationPending = false, hasResumableSearch = true) }
        val walks = SchedulingRoster(arms, snapshots, BooleanArray(2), BooleanArray(2))
        val scheduler = PortfolioScheduler(walks, timed, fixedBandit(2, 0))
        for ((arm, violation) in listOf(0 to 10.0, 1 to 100.0, 0 to 10.0, 0 to 10.0, 1 to 50.0)) {
            val claim = checkNotNull(scheduler.claim(0) { it == arm })
            clock += claim.sliceMillis.milliseconds
            val stats = SolveStats(ls = LocalSearchStats(incumbentViolation = violation))
            scheduler.settle(claim, stats, newSearch = claim.probing, work = 30,
                failed = false, initializationCancelled = false)
            scheduler.finish(claim, claim.started.elapsedNow().inWholeNanoseconds)
        }

        val followUp = checkNotNull(scheduler.claim(0))
        assertEquals(1, followUp.arm)
        clock += followUp.sliceMillis.milliseconds
        val stalled = SolveStats(ls = LocalSearchStats(incumbentViolation = 50.0))
        scheduler.settle(followUp, stalled, newSearch = false, work = 30,
            failed = false, initializationCancelled = false)
        scheduler.finish(followUp, followUp.started.elapsedNow().inWholeNanoseconds)

        assertEquals(0, checkNotNull(scheduler.claim(0)).arm)
    }

    @Test
    fun `a large shared violation reduction should still leave time for faster walks`() {
        val snapshots = Array(2) { ArmSnapshot(preparationPending = false, hasResumableSearch = true) }
        val walks = SchedulingRoster(arms, snapshots, BooleanArray(2), BooleanArray(2))
        val scheduler = PortfolioScheduler(walks, timed, fixedBandit(2, 1))
        var fastMillis = 0L
        for ((arm, violation) in listOf(0 to 10.0, 1 to 100.0, 0 to 10.0, 0 to 10.0, 1 to 1.0)) {
            val claim = checkNotNull(scheduler.claim(0) { it == arm })
            clock += claim.sliceMillis.milliseconds
            if (arm == 0) fastMillis += claim.sliceMillis
            val stats = SolveStats(ls = LocalSearchStats(incumbentViolation = violation))
            val work = if (arm == 0) limits.baseWork else 30L
            scheduler.settle(claim, stats, newSearch = claim.probing, work = work,
                failed = false, initializationCancelled = false)
            scheduler.finish(claim, claim.started.elapsedNow().inWholeNanoseconds)
        }

        val leader = checkNotNull(scheduler.claim(0))

        assertTrue(leader.sliceMillis <= fastMillis)
    }

    @Test
    fun `reproducible rewards and observations should ignore the clock`() {
        val settings = SchedulerSettings(limits, clock, lanes = 1, workScheduled = true)
        val states = listOf(10, 1_000).map { duration ->
            val bandit = DiscountedThompson(2, Random(0), 200.0)
            val scheduler = PortfolioScheduler(roster, settings, bandit)
            repeat(2) {
                val claim = checkNotNull(scheduler.claim(0))
                clock += if (claim.arm == 0) 100.milliseconds else duration.milliseconds
                scheduler.credit(claim.arm, Signal.Violation, 0.5)
                scheduler.settle(claim, null, newSearch = true, work = claim.sliceWork,
                    failed = false, initializationCancelled = false)
                scheduler.finish(claim, claim.started.elapsedNow().inWholeNanoseconds)
            }
            bandit.exportState()
        }

        assertEquals(states.first(), states.last())
    }
}
