package com.eignex.klause.portfolio

import com.eignex.klause.solver.resources.NodeBudget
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

    @Test
    fun `a slow zero reward turn on a single local search or lns arm should weigh more than a brief one`() {
        val mixedLimits = SliceLimits(
            baseMillis = 2_000,
            maxMillis = 10_000,
            baseWork = 10_000,
            maxWork = 150_000,
            growth = 2.0,
            probeMillis = 300,
            probeWork = 1_250,
        )
        for (family in listOf(ArmFamily.LocalSearch, ArmFamily.Lns)) {
            val failures = listOf(10L, mixedLimits.baseMillis).map { duration ->
                val mixed = SchedulingRoster(
                    listOf(
                        SchedulingArm(ArmFamily.Backtrack, SEARCH_SIGNALS),
                        SchedulingArm(family, COUNTED_SIGNALS),
                    ),
                    Array(2) { ArmSnapshot(preparationPending = false, hasResumableSearch = true) },
                    BooleanArray(2),
                    BooleanArray(2),
                )
                val bandit = DiscountedThompson(2, Random(0), 200.0)
                val scheduler = PortfolioScheduler(mixed, SchedulerSettings(mixedLimits, clock, 1, false), bandit)
                scheduler.endFeasibilityCoverage()
                scheduler.startImprovementPhase()
                val probe = checkNotNull(scheduler.claim(0) { it == 1 })
                clock += duration.milliseconds
                scheduler.settle(probe, null, newSearch = true, work = 10,
                    failed = false, initializationCancelled = false)
                scheduler.finish(probe, probe.started.elapsedNow().inWholeNanoseconds)
                checkNotNull((bandit.exportState() as DiscountedThompsonState).failures)[1]
            }

            assertTrue(failures.last() > failures.first())
        }
    }

    @Test
    fun `a stalled single local search or lns arm should be bounded by its least served peer`() {
        for (family in listOf(ArmFamily.LocalSearch, ArmFamily.Lns)) {
            val mixed = SchedulingRoster(
                listOf(
                    SchedulingArm(ArmFamily.Backtrack, SEARCH_SIGNALS),
                    SchedulingArm(family, COUNTED_SIGNALS),
                ),
                Array(2) { ArmSnapshot(preparationPending = false, hasResumableSearch = true) },
                BooleanArray(2),
                BooleanArray(2),
            )
            val mixedLimits = SliceLimits(
                baseMillis = 2_000,
                maxMillis = 10_000,
                baseWork = 5_000,
                maxWork = 150_000,
                growth = 2.0,
                probeMillis = 300,
                probeWork = 1_250,
            )
            val scheduler = PortfolioScheduler(
                mixed,
                SchedulerSettings(mixedLimits, clock, 1, false),
                fixedBandit(2, 1),
            )
            scheduler.endFeasibilityCoverage()
            scheduler.startImprovementPhase()
            val btProbe = checkNotNull(scheduler.claim(0) { it == 0 })
            clock += 50.milliseconds
            scheduler.settle(btProbe, null, newSearch = true, work = btProbe.sliceWork,
                failed = false, initializationCancelled = false)
            scheduler.finish(btProbe, btProbe.started.elapsedNow().inWholeNanoseconds)

            val obsProbe = checkNotNull(scheduler.claim(0) { it == 1 })
            clock += 500.milliseconds
            scheduler.settle(obsProbe, null, newSearch = true, work = 100,
                failed = false, initializationCancelled = false)
            scheduler.finish(obsProbe, obsProbe.started.elapsedNow().inWholeNanoseconds)

            val btTurn = checkNotNull(scheduler.claim(0) { it == 0 })
            clock += 50.milliseconds
            scheduler.settle(btTurn, null, newSearch = false, work = btTurn.sliceWork,
                failed = false, initializationCancelled = false)
            scheduler.finish(btTurn, btTurn.started.elapsedNow().inWholeNanoseconds)

            val next = checkNotNull(scheduler.claim(0) { it == 1 })
            assertEquals(mixedLimits.probeMillis, next.sliceMillis)
        }
    }

    @Test
    fun `a productive single local search or lns arm should earn its full grown turn`() {
        for (family in listOf(ArmFamily.LocalSearch, ArmFamily.Lns)) {
            val mixed = SchedulingRoster(
                listOf(
                    SchedulingArm(ArmFamily.Backtrack, SEARCH_SIGNALS),
                    SchedulingArm(family, COUNTED_SIGNALS),
                ),
                Array(2) { ArmSnapshot(preparationPending = false, hasResumableSearch = true) },
                BooleanArray(2),
                BooleanArray(2),
            )
            val mixedLimits = SliceLimits(
                baseMillis = 2_000,
                maxMillis = 10_000,
                baseWork = 5_000,
                maxWork = 150_000,
                growth = 2.0,
                probeMillis = 300,
                probeWork = 1_250,
            )
            val scheduler = PortfolioScheduler(
                mixed,
                SchedulerSettings(mixedLimits, clock, 1, false),
                fixedBandit(2, 1),
            )
            scheduler.endFeasibilityCoverage()
            scheduler.startImprovementPhase()
            val btProbe = checkNotNull(scheduler.claim(0) { it == 0 })
            clock += 50.milliseconds
            scheduler.settle(btProbe, null, newSearch = true, work = btProbe.sliceWork,
                failed = false, initializationCancelled = false)
            scheduler.finish(btProbe, btProbe.started.elapsedNow().inWholeNanoseconds)

            val obsProbe = checkNotNull(scheduler.claim(0) { it == 1 })
            clock += 500.milliseconds
            scheduler.credit(obsProbe.arm, Signal.Improvement, 1.0)
            scheduler.settle(obsProbe, null, newSearch = true, work = 100,
                failed = false, initializationCancelled = false)
            scheduler.finish(obsProbe, obsProbe.started.elapsedNow().inWholeNanoseconds)

            val btTurn = checkNotNull(scheduler.claim(0) { it == 0 })
            clock += 50.milliseconds
            scheduler.settle(btTurn, null, newSearch = false, work = btTurn.sliceWork,
                failed = false, initializationCancelled = false)
            scheduler.finish(btTurn, btTurn.started.elapsedNow().inWholeNanoseconds)

            val next = checkNotNull(scheduler.claim(0) { it == 1 })
            assertTrue(next.sliceMillis > mixedLimits.baseMillis)
        }
    }

    @Test
    fun `a mixed portfolio should score shared signals by elapsed time when not work scheduled`() {
        val mixed = SchedulingRoster(
            listOf(
                SchedulingArm(ArmFamily.Backtrack, SEARCH_SIGNALS),
                SchedulingArm(ArmFamily.LocalSearch, COUNTED_SIGNALS),
            ),
            Array(2) { ArmSnapshot(preparationPending = false, hasResumableSearch = true) },
            BooleanArray(2),
            BooleanArray(2),
        )
        val scheduler = PortfolioScheduler(mixed, timed, fixedBandit(2, 0))
        scheduler.endFeasibilityCoverage()
        scheduler.startImprovementPhase()

        val slowLs = checkNotNull(scheduler.claim(0) { it == 1 })
        clock += 1_000.milliseconds
        scheduler.credit(slowLs.arm, Signal.Improvement, 1.0)
        scheduler.settle(slowLs, null, newSearch = true, work = 30, failed = false, initializationCancelled = false)
        scheduler.finish(slowLs, slowLs.started.elapsedNow().inWholeNanoseconds)

        val fastBt = checkNotNull(scheduler.claim(0) { it == 0 })
        clock += 100.milliseconds
        scheduler.credit(fastBt.arm, Signal.Improvement, 1.0)
        val result = scheduler.settle(fastBt, null, newSearch = true, work = fastBt.sliceWork,
            failed = false, initializationCancelled = false)

        assertTrue(result.reward > 0.5)
    }

    @Test
    fun `work scheduled mixed portfolios should ignore the clock for single local search and lns arms`() {
        for (family in listOf(ArmFamily.LocalSearch, ArmFamily.Lns)) {
            val mixedLimits = SliceLimits(2_000, 10_000, 5_000, 150_000, 2.0, probeMillis = 300, probeWork = 1_250)
            val settings = SchedulerSettings(mixedLimits, clock, lanes = 1, workScheduled = true)
            val runs = listOf(10, 2_000).map { duration ->
                val mixed = SchedulingRoster(
                    listOf(
                        SchedulingArm(ArmFamily.Backtrack, SEARCH_SIGNALS),
                        SchedulingArm(family, COUNTED_SIGNALS),
                    ),
                    Array(2) { ArmSnapshot(preparationPending = false, hasResumableSearch = true) },
                    BooleanArray(2),
                    BooleanArray(2),
                )
                val bandit = DiscountedThompson(2, Random(0), 200.0)
                val scheduler = PortfolioScheduler(mixed, settings, bandit)
                scheduler.endFeasibilityCoverage()
                scheduler.startImprovementPhase()
                val btProbe = checkNotNull(scheduler.claim(0) { it == 0 })
                clock += 50.milliseconds
                scheduler.settle(btProbe, null, newSearch = true, work = btProbe.sliceWork,
                    failed = false, initializationCancelled = false)
                scheduler.finish(btProbe, btProbe.started.elapsedNow().inWholeNanoseconds)

                val obsProbe = checkNotNull(scheduler.claim(0) { it == 1 })
                clock += duration.milliseconds
                scheduler.settle(obsProbe, null, newSearch = true, work = 100,
                    failed = false, initializationCancelled = false)
                scheduler.finish(obsProbe, obsProbe.started.elapsedNow().inWholeNanoseconds)

                val next = checkNotNull(scheduler.claim(0) { it == 1 })
                bandit.exportState() to next.sliceMillis
            }

            assertEquals(runs.first(), runs.last())
        }
    }

    @Test
    fun `timed mixed portfolio should weight backtrack bandit failures by elapsed time`() {
        val mixedLimits = SliceLimits(
            baseMillis = 2_000,
            maxMillis = 10_000,
            baseWork = 5_000,
            maxWork = 150_000,
            growth = 2.0,
            probeMillis = 300,
            probeWork = 1_250,
        )
        val failures = listOf(50L, mixedLimits.baseMillis).map { duration ->
            val mixed = SchedulingRoster(
                listOf(
                    SchedulingArm(ArmFamily.Backtrack, SEARCH_SIGNALS),
                    SchedulingArm(ArmFamily.LocalSearch, COUNTED_SIGNALS),
                ),
                Array(2) { ArmSnapshot(preparationPending = false, hasResumableSearch = true) },
                BooleanArray(2),
                BooleanArray(2),
            )
            val bandit = DiscountedThompson(2, Random(0), 200.0)
            val scheduler = PortfolioScheduler(mixed, SchedulerSettings(mixedLimits, clock, 1, false), bandit)
            scheduler.endFeasibilityCoverage()
            scheduler.startImprovementPhase()
            val turn = checkNotNull(scheduler.claim(0) { it == 0 })
            clock += duration.milliseconds
            scheduler.settle(turn, null, newSearch = true, work = turn.fullSliceWork,
                failed = false, initializationCancelled = false)
            scheduler.finish(turn, turn.started.elapsedNow().inWholeNanoseconds)
            checkNotNull((bandit.exportState() as DiscountedThompsonState).failures)[0]
        }

        assertTrue(failures.last() > failures.first())
    }

    @Test
    fun `timed pre incumbent backtrack selection should pick least elapsed peer over least work`() {
        for (workScheduled in listOf(false, true)) {
            val mixed = SchedulingRoster(
                listOf(
                    SchedulingArm(ArmFamily.Backtrack, SEARCH_SIGNALS, backtrackArm = BacktrackArm.SatOptimized),
                    SchedulingArm(ArmFamily.Backtrack, SEARCH_SIGNALS, backtrackArm = BacktrackArm.DomWdeg),
                    SchedulingArm(ArmFamily.LocalSearch, COUNTED_SIGNALS),
                ),
                Array(3) { ArmSnapshot(preparationPending = false, hasResumableSearch = true) },
                BooleanArray(3),
                BooleanArray(3),
            )
            val localClock = TestTimeSource()
            val settings = SchedulerSettings(limits, localClock, lanes = 1, workScheduled = workScheduled)
            val scheduler = PortfolioScheduler(mixed, settings, fixedBandit(3, 1))
            repeat(FAST_START_COMPLETE_PROBES) { turn ->
                val fast = checkNotNull(scheduler.claim(0) { it == 0 })
                localClock += 20.milliseconds
                scheduler.settle(fast, null, newSearch = turn == 0, work = 5_000L, failed = false,
                    initializationCancelled = false)
                scheduler.finish(fast, fast.started.elapsedNow().inWholeNanoseconds)
            }
            val slow = checkNotNull(scheduler.claim(0) { it == 1 })
            localClock += 1_000.milliseconds
            scheduler.settle(slow, null, newSearch = true, work = 100L, failed = false,
                initializationCancelled = false)
            scheduler.finish(slow, slow.started.elapsedNow().inWholeNanoseconds)
            val ls = checkNotNull(scheduler.claim(0) { it == 2 })
            localClock += 1_000.milliseconds
            scheduler.settle(ls, null, newSearch = true, work = 1_000L, failed = false,
                initializationCancelled = false)
            scheduler.finish(ls, ls.started.elapsedNow().inWholeNanoseconds)

            val next = checkNotNull(scheduler.claim(0) { it != 2 })

            assertEquals(if (workScheduled) 1 else 0, next.arm, "workScheduled=$workScheduled")
        }
    }

    @Test
    fun `timed backtrack resumption slice should scale work once mature while staying capped in early turns`() {
        val mixedLimits = SliceLimits(
            baseMillis = 2_000,
            maxMillis = 60_000,
            baseWork = 5_000,
            maxWork = 150_000,
            growth = 1.5,
            probeMillis = 300,
            probeWork = 5_000,
        )
        for (budget in listOf<NodeBudget?>(null, NodeBudget(500_000L))) {
            val mixed = SchedulingRoster(
                listOf(
                    SchedulingArm(ArmFamily.Backtrack, SEARCH_SIGNALS),
                    SchedulingArm(ArmFamily.LocalSearch, COUNTED_SIGNALS),
                ),
                Array(2) { ArmSnapshot(preparationPending = false, hasResumableSearch = true) },
                BooleanArray(2),
                BooleanArray(2),
            )
            val localClock = TestTimeSource()
            val settings = SchedulerSettings(
                mixedLimits,
                localClock,
                lanes = 1,
                workScheduled = false,
                nodeBudget = budget,
            )
            val scheduler = PortfolioScheduler(mixed, settings, fixedBandit(2, 0))
            repeat(FAST_START_COMPLETE_PROBES) { turn ->
                val bt = checkNotNull(scheduler.claim(0) { it == 0 })
                localClock += 5.milliseconds
                scheduler.settle(bt, null, newSearch = turn == 0, work = 5_000L, failed = false,
                    initializationCancelled = false)
                scheduler.finish(bt, bt.started.elapsedNow().inWholeNanoseconds)
            }
            val ls = checkNotNull(scheduler.claim(0) { it == 1 })
            localClock += 50.milliseconds
            scheduler.settle(ls, null, newSearch = true, work = 5_000L, failed = false,
                initializationCancelled = false)
            scheduler.finish(ls, ls.started.elapsedNow().inWholeNanoseconds)

            val early = checkNotNull(scheduler.claim(0) { it == 0 })
            assertEquals(mixedLimits.baseWork, early.sliceWork)
            localClock += 5.milliseconds
            scheduler.settle(early, null, newSearch = false, work = early.sliceWork, failed = false,
                initializationCancelled = false)
            scheduler.finish(early, early.started.elapsedNow().inWholeNanoseconds)

            // Advance the shared work ladder to maxWork and complete early segments.
            repeat(10) {
                val turn = checkNotNull(scheduler.claim(0) { it == 0 })
                localClock += 5.milliseconds
                scheduler.settle(turn, null, newSearch = false, work = turn.sliceWork, failed = false,
                    initializationCancelled = false)
                scheduler.finish(turn, turn.started.elapsedNow().inWholeNanoseconds)
            }

            val resumed = checkNotNull(scheduler.claim(0) { it == 0 })

            if (budget == null) {
                assertEquals(MAX_TIMED_BACKTRACK_WORK, resumed.sliceWork)
            } else {
                assertTrue(resumed.sliceWork in 200_000L..250_000L, "budgeted sliceWork=${resumed.sliceWork}")
            }
        }
    }

    @Test
    fun `timed backtrack resumption slice should honor explicit max work caps at or above the default`() {
        for (cappedLimits in listOf(
            SliceLimits(2_000, 60_000, 5_000, 200_000L, 1.5, probeMillis = 300, probeWork = 5_000),
            SliceLimits(
                2_000,
                60_000,
                5_000,
                DEFAULT_MAX_SLICE_WORK,
                1.5,
                probeMillis = 300,
                probeWork = 5_000,
                explicitMaxWork = true,
            ),
        )) {
            val mixed = SchedulingRoster(
                listOf(
                    SchedulingArm(ArmFamily.Backtrack, SEARCH_SIGNALS),
                    SchedulingArm(ArmFamily.LocalSearch, COUNTED_SIGNALS),
                ),
                Array(2) { ArmSnapshot(preparationPending = false, hasResumableSearch = true) },
                BooleanArray(2),
                BooleanArray(2),
            )
            val localClock = TestTimeSource()
            val settings = SchedulerSettings(cappedLimits, localClock, lanes = 1, workScheduled = false)
            val scheduler = PortfolioScheduler(mixed, settings, fixedBandit(2, 0))
            repeat(FAST_START_COMPLETE_PROBES) { turn ->
                val bt = checkNotNull(scheduler.claim(0) { it == 0 })
                localClock += 5.milliseconds
                scheduler.settle(bt, null, newSearch = turn == 0, work = 5_000L, failed = false,
                    initializationCancelled = false)
                scheduler.finish(bt, bt.started.elapsedNow().inWholeNanoseconds)
            }
            val ls = checkNotNull(scheduler.claim(0) { it == 1 })
            localClock += 50.milliseconds
            scheduler.settle(ls, null, newSearch = true, work = 5_000L, failed = false,
                initializationCancelled = false)
            scheduler.finish(ls, ls.started.elapsedNow().inWholeNanoseconds)
            repeat(12) {
                val turn = checkNotNull(scheduler.claim(0) { it == 0 })
                localClock += 5.milliseconds
                scheduler.settle(turn, null, newSearch = false, work = turn.sliceWork, failed = false,
                    initializationCancelled = false)
                scheduler.finish(turn, turn.started.elapsedNow().inWholeNanoseconds)
            }

            val resumed = checkNotNull(scheduler.claim(0) { it == 0 })

            assertEquals(cappedLimits.maxWork, resumed.sliceWork, "maxWork=${cappedLimits.maxWork}")
        }
    }
}
