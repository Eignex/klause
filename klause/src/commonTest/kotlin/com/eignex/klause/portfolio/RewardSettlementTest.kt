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
    fun `a walk catching up to a better peer should earn a longer turn without shared credit`() {
        val snapshots = Array(2) { ArmSnapshot(preparationPending = false, hasResumableSearch = true) }
        val walks = SchedulingRoster(arms, snapshots, BooleanArray(2), BooleanArray(2))
        val durations = listOf(100.0, 50.0).map { lastViolation ->
            val scheduler = PortfolioScheduler(walks, timed, fixedBandit(2, 1))
            for ((arm, violation) in listOf(0 to 10.0, 1 to 100.0, 0 to 10.0, 0 to 10.0, 1 to lastViolation)) {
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

        assertTrue(durations.last() > durations.first())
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
