package com.eignex.klause.portfolio

import com.eignex.klause.engine.ResumableSearch
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.stats.LocalSearchStats
import com.eignex.klause.stats.LpStatsSink
import com.eignex.klause.stats.ProblemClass
import com.eignex.klause.stats.ProblemProfile
import com.eignex.klause.stats.SearchStats
import com.eignex.klause.stats.SolveStats
import com.eignex.klause.util.ExecutionControl
import com.eignex.kumulant.stat.summary.SumResult
import kotlin.math.pow
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertTrue
import kotlin.time.Duration.Companion.milliseconds
import kotlin.time.TestTimeSource

class CoveragePolicyTest {
    private val limits = SliceLimits(1, 10, 10, 100, 1.5)

    @Test
    fun `an LP arm without completed solves should keep its pre feasibility reservation`() {
        for (completedSolve in listOf(false, true)) {
            val arms = listOf(
                SchedulingArm(ArmFamily.Backtrack, emptySet(), backtrackArm = BacktrackArm.LpDefault),
                SchedulingArm(ArmFamily.Backtrack, emptySet(), backtrackArm = BacktrackArm.SatOptimized),
                SchedulingArm(ArmFamily.LocalSearch, emptySet()),
                SchedulingArm(ArmFamily.LocalSearch, emptySet()),
            )
            val roster = SchedulingRoster(
                arms,
                Array(arms.size) { ArmSnapshot() },
                BooleanArray(arms.size),
                BooleanArray(arms.size),
            )
            val settings = SchedulerSettings(
                limits,
                TestTimeSource(),
                lanes = 1,
                workScheduled = true,
                minShares = doubleArrayOf(LINEAR_MIP_LP_SHARE, 0.0, 0.0, 0.0),
            )
            val scheduler = PortfolioScheduler(roster, settings, fixedBandit(arms.size, 0))
            val lp = LpStatsSink().also {
                if (completedSolve) it.observeSolve()
                it.observeWork(100_000L)
            }.snapshot()
            repeat(arms.size + 1) {
                val claim = checkNotNull(scheduler.claim(0))
                val stats = if (claim.arm == 0) SolveStats(lp = lp) else null
                scheduler.settle(
                    claim,
                    stats,
                    newSearch = claim.initialProbe,
                    work = claim.sliceWork,
                    failed = false,
                    initializationCancelled = false,
                )
                scheduler.finish(claim, 0L)
            }

            val next = checkNotNull(scheduler.claim(0))

            assertEquals(if (completedSolve) 1 else 0, next.arm, "completedSolve=$completedSolve")
        }
    }

    @Test
    fun `stalled local search and ALNS arms should taper during optimality proofs`() {
        val clock = TestTimeSource()
        val elapsed = LongArray(3)
        var btSlices = 0
        val btBase = ScriptedSearch({ it == 0 }) {
            btSlices++
            elapsed[0] += 100L
            clock += 100.milliseconds
        }
        val bt = object : ResumableSearch by btBase {
            override val stats: SolveStats
                get() = SolveStats(search = SearchStats(glueClauses = SumResult(btSlices.toDouble())))
        }
        val workers = listOf(
            trackingWorker("bt", 0, bt).also { it.restartingSearch = true },
            trackingWorker("ls", 1, ScriptedSearch({ false }) {
                elapsed[1] += 100L
                clock += 100.milliseconds
            }).also { it.family = ArmFamily.LocalSearch },
            trackingWorker("alns", 2, ScriptedSearch({ false }) {
                elapsed[2] += 100L
                clock += 100.milliseconds
            }).also {
                it.family = ArmFamily.Lns
                it.improvementOnly = true
            },
        )

        val result = Portfolio(workers, fixedBandit(3, 1), reseedStaleThreshold = 0).also {
            it.runTimeSource = clock
        }.use { it.minimize(ExecutionControl { elapsed.sum() >= 20_000L }) }

        assertIs<MinimizeResult.BestFound>(result)
        val incomplete = elapsed[1] + elapsed[2]
        assertTrue(elapsed[0] > 7 * incomplete, "complete=${elapsed[0]} incomplete=$incomplete")
        assertTrue(incomplete > 0L)
    }

    @Test
    fun `stalled local search should taper during unsat feasibility proofs`() {
        val clock = TestTimeSource()
        val elapsed = LongArray(2)
        val workers = listOf(
            trackingWorker("bt", 0, ScriptedSearch({ false }) {
                elapsed[0] += 100L
                clock += 100.milliseconds
            }).also { it.restartingSearch = true },
            trackingWorker("ls", 1, ScriptedSearch({ false }) {
                elapsed[1] += 100L
                clock += 100.milliseconds
            }).also { it.family = ArmFamily.LocalSearch },
        )
        val profile = ProblemProfile(ProblemClass.FiniteCp, optimizing = false, wide = false, scheduling = false)

        val result = Portfolio(workers, fixedBandit(2, 1), reseedStaleThreshold = 0, profile = profile).also {
            it.runTimeSource = clock
        }.use { it.minimize(ExecutionControl { elapsed.sum() >= 20_000L }) }

        assertIs<MinimizeResult.Unknown>(result)
        assertTrue(elapsed[0] > 7 * elapsed[1], "complete=${elapsed[0]} incomplete=${elapsed[1]}")
        assertTrue(elapsed[1] > 0L)
    }

    @Test
    fun `incomplete arm tapering should reset once improvements resume`() {
        val clock = TestTimeSource()
        val slices = IntArray(2)
        val stallTurns = INCOMPLETE_TAPER_STALE_SEGMENTS + 2
        var completeAfterBreakthrough = 0
        var incompleteAfterBreakthrough = 0
        val workers = listOf(
            trackingWorker("bt", 0, ScriptedSearch({ it == 0 }, start = 1_000.0) {
                slices[0]++
                if (slices[1] > stallTurns) completeAfterBreakthrough++
                clock += 100.milliseconds
            }).also { it.restartingSearch = true },
            trackingWorker("ls", 1, ScriptedSearch({ it >= stallTurns }, start = 500.0) {
                slices[1]++
                if (slices[1] > stallTurns) incompleteAfterBreakthrough++
                clock += 100.milliseconds
            }).also { it.family = ArmFamily.LocalSearch },
        )

        val result = Portfolio(workers, fixedBandit(2, 1), reseedStaleThreshold = 0).also {
            it.runTimeSource = clock
        }.use { it.minimize(ExecutionControl { incompleteAfterBreakthrough >= 20 || slices.sum() >= 300 }) }

        assertTrue(assertIs<MinimizeResult.BestFound>(result).objectiveValue < 490.0)
        assertTrue(
            incompleteAfterBreakthrough > 2 * completeAfterBreakthrough,
            "after breakthrough incomplete=$incompleteAfterBreakthrough complete=$completeAfterBreakthrough",
        )
    }

    @Test
    fun `violation progress before feasibility should keep local search untapered`() {
        val clock = TestTimeSource()
        val elapsed = LongArray(2)
        val slices = IntArray(2)
        val lsBase = ScriptedSearch({ false }) {
            slices[1]++
            elapsed[1] += 100L
            clock += 100.milliseconds
        }
        val ls = object : ResumableSearch by lsBase {
            override val stats: SolveStats
                get() = SolveStats(
                    ls = LocalSearchStats(
                        moves = SumResult(slices[1] * 10.0),
                        incumbentViolation = 1_000_000.0 * 0.5.pow(slices[1]),
                    ),
                )
        }
        val workers = listOf(
            trackingWorker("bt", 0, ScriptedSearch({ false }) {
                slices[0]++
                elapsed[0] += 100L
                clock += 100.milliseconds
            }),
            PortfolioWorker.ofMinimize("ls", 1, countsInstructions = true, resumable = { ls }) { _, _, _, _ ->
                error("the retained handle must resume")
            },
        )

        Portfolio(workers, fixedBandit(2, 1), reseedStaleThreshold = 0).also {
            it.runTimeSource = clock
        }.use { it.minimize(ExecutionControl { elapsed.sum() >= 10_000L }) }

        assertTrue(elapsed[1] >= elapsed.sum() / 3, "active LS received ${elapsed[1]} of ${elapsed.sum()}")
    }

    @Test
    fun `stalled incomplete arms should taper in work scheduled runs`() {
        val work = LongArray(3)
        val workers = listOf(
            trackingWorker("bt", 0, ScriptedSearch({ it == 0 }) { work[0]++ }).also { it.restartingSearch = true },
            trackingWorker("ls", 1, ScriptedSearch({ false }) { work[1]++ }).also { it.family = ArmFamily.LocalSearch },
            trackingWorker("alns", 2, ScriptedSearch({ false }) { work[2]++ }).also {
                it.family = ArmFamily.Lns
                it.improvementOnly = true
            },
        )

        Portfolio(
            workers,
            fixedBandit(3, 1),
            reseedStaleThreshold = 0,
            baseSliceWork = 1,
            maxSliceWork = 1,
            diagnostics = PortfolioDiagnostics(200),
        ).also { it.runTimeSource = TestTimeSource() }.use { it.minimize() }

        val incomplete = work[1] + work[2]
        assertTrue(work[0] > 4 * incomplete, "complete=${work[0]} incomplete=$incomplete")
        assertTrue(incomplete > 0L)
    }

    @Test
    fun `non restarting proof worker should receive expanded share after incomplete arms taper`() {
        val clock = TestTimeSource()
        val elapsed = LongArray(3)
        val workers = listOf(
            trackingWorker("restarting", 0, ScriptedSearch({ it == 0 }) {
                elapsed[0] += 100L
                clock += 100.milliseconds
            }).also { it.restartingSearch = true },
            trackingWorker("retained", 1, ScriptedSearch({ false }) {
                elapsed[1] += 100L
                clock += 100.milliseconds
            }),
            trackingWorker("ls", 2, ScriptedSearch({ false }) {
                elapsed[2] += 100L
                clock += 100.milliseconds
            }).also { it.family = ArmFamily.LocalSearch },
        )

        Portfolio(workers, fixedBandit(3, 2), reseedStaleThreshold = 0).also {
            it.runTimeSource = clock
        }.use { it.minimize(ExecutionControl { elapsed.sum() >= 20_000L }) }

        val postIncumbent = elapsed.sum() - 100L
        assertTrue(elapsed[1] > postIncumbent * 0.35, "retained=${elapsed[1]} postIncumbent=$postIncumbent")
        assertTrue(elapsed[2] < postIncumbent * 0.20, "incomplete=${elapsed[2]} postIncumbent=$postIncumbent")
    }

    @Test
    fun `stalled incomplete arm should keep running when no complete proof peer is free`() {
        val arms = listOf(
            SchedulingArm(ArmFamily.Backtrack, emptySet(), restartingSearch = true),
            SchedulingArm(ArmFamily.LocalSearch, emptySet()),
            SchedulingArm(ArmFamily.LocalSearch, emptySet()),
        )
        val busy = BooleanArray(3)
        val roster = SchedulingRoster(arms, Array(3) { ArmSnapshot(hasResumableSearch = true) }, busy, BooleanArray(3))
        val settings = SchedulerSettings(limits, TestTimeSource(), lanes = 2, workScheduled = true)
        val scheduler = PortfolioScheduler(roster, settings, fixedBandit(3, 1))
        scheduler.endFeasibilityCoverage()
        scheduler.incumbentImproved(0)
        scheduler.startImprovementPhase()
        repeat(INCOMPLETE_TAPER_STALE_SEGMENTS + 3) {
            val claim = checkNotNull(scheduler.claim(0) { it == 1 })
            scheduler.settle(claim, null, newSearch = claim.initialProbe, work = claim.sliceWork, failed = false,
                initializationCancelled = false)
            scheduler.finish(claim, 0L)
        }
        val secondProbe = checkNotNull(scheduler.claim(0) { it == 2 })
        scheduler.settle(secondProbe, null, newSearch = true, work = secondProbe.sliceWork, failed = false,
            initializationCancelled = false)
        scheduler.finish(secondProbe, 0L)
        busy[0] = true

        val next = checkNotNull(scheduler.claim(1))

        assertTrue(next.arm == 1 || next.arm == 2)
    }

    @Test
    fun `unprobed incomplete arm should still wake while a peer is tapered`() {
        val arms = listOf(
            SchedulingArm(ArmFamily.Backtrack, emptySet(), restartingSearch = true),
            SchedulingArm(ArmFamily.LocalSearch, emptySet()),
            SchedulingArm(ArmFamily.LocalSearch, emptySet()),
        )
        val roster = SchedulingRoster(
            arms,
            Array(3) { ArmSnapshot(hasResumableSearch = true) },
            BooleanArray(3),
            BooleanArray(3),
        )
        val settings = SchedulerSettings(limits, TestTimeSource(), lanes = 2, workScheduled = true)
        val scheduler = PortfolioScheduler(roster, settings, fixedBandit(3, 1))
        val btProbe = checkNotNull(scheduler.claim(0) { it == 0 })
        scheduler.settle(btProbe, null, newSearch = true, work = btProbe.sliceWork, failed = false,
            initializationCancelled = false)
        scheduler.finish(btProbe, 0L)
        scheduler.endFeasibilityCoverage()
        scheduler.incumbentImproved(0)
        scheduler.startImprovementPhase()
        repeat(INCOMPLETE_TAPER_STALE_SEGMENTS + 2) {
            val claim = checkNotNull(scheduler.claim(0) { it == 1 })
            scheduler.settle(claim, null, newSearch = claim.initialProbe, work = claim.sliceWork, failed = false,
                initializationCancelled = false)
            scheduler.finish(claim, 0L)
        }

        val next = checkNotNull(scheduler.claim(0))

        assertEquals(2, next.arm)
    }

    @Test
    fun `opening incomplete segment with search work should count toward tapering`() {
        for (searchedAfterPrep in listOf(false, true)) {
            val arms = listOf(
                SchedulingArm(ArmFamily.Backtrack, emptySet(), restartingSearch = true),
                SchedulingArm(ArmFamily.LocalSearch, emptySet()),
            )
            val roster = SchedulingRoster(
                arms,
                Array(2) { ArmSnapshot(hasResumableSearch = true) },
                BooleanArray(2),
                BooleanArray(2),
            )
            val settings = SchedulerSettings(limits, TestTimeSource(), lanes = 1, workScheduled = true)
            val scheduler = PortfolioScheduler(roster, settings, fixedBandit(2, 1))
            repeat(FAST_START_COMPLETE_PROBES) { turn ->
                val btProbe = checkNotNull(scheduler.claim(0) { it == 0 })
                scheduler.settle(btProbe, null, newSearch = turn == 0, work = btProbe.sliceWork, failed = false,
                    initializationCancelled = false)
                scheduler.finish(btProbe, 0L)
            }
            repeat(INCOMPLETE_TAPER_STALE_SEGMENTS) { turn ->
                val claim = checkNotNull(scheduler.claim(0) { it == 1 })
                if (turn == 0) claim.preparing = true
                val work = if (turn == 0 && !searchedAfterPrep) 0L else claim.sliceWork
                scheduler.settle(claim, null, newSearch = turn == 0, work = work, failed = false,
                    initializationCancelled = false)
                if (turn == INCOMPLETE_TAPER_STALE_SEGMENTS - 1) {
                    scheduler.paused(claim, openingConsumedSlice = true, noMoves = false)
                }
                scheduler.finish(claim, 0L)
            }
            scheduler.endFeasibilityCoverage()

            val next = checkNotNull(scheduler.claim(0))

            assertEquals(if (searchedAfterPrep) 0 else 1, next.arm, "searchedAfterPrep=$searchedAfterPrep")
        }
    }

    @Test
    fun `multiple pre incumbent local search walks should not taper while a peer catches up`() {
        val arms = listOf(
            SchedulingArm(ArmFamily.Backtrack, emptySet(), restartingSearch = true),
            SchedulingArm(ArmFamily.LocalSearch, COUNTED_SIGNALS),
            SchedulingArm(ArmFamily.LocalSearch, COUNTED_SIGNALS),
        )
        val roster = SchedulingRoster(
            arms,
            Array(3) { ArmSnapshot(hasResumableSearch = true) },
            BooleanArray(3),
            BooleanArray(3),
        )
        val settings = SchedulerSettings(limits, TestTimeSource(), lanes = 1, workScheduled = true)
        val scheduler = PortfolioScheduler(roster, settings, fixedBandit(3, 2))
        repeat(FAST_START_COMPLETE_PROBES) { turn ->
            val btProbe = checkNotNull(scheduler.claim(0) { it == 0 })
            scheduler.settle(btProbe, null, newSearch = turn == 0, work = btProbe.sliceWork, failed = false,
                initializationCancelled = false)
            scheduler.finish(btProbe, 0L)
        }
        val leaderClaim = checkNotNull(scheduler.claim(0) { it == 1 })
        val leaderStats = SolveStats(ls = LocalSearchStats(moves = SumResult(10.0), incumbentViolation = 10.0))
        scheduler.settle(leaderClaim, leaderStats, newSearch = true, work = leaderClaim.sliceWork, failed = false,
            initializationCancelled = false)
        scheduler.finish(leaderClaim, 0L)
        repeat(INCOMPLETE_TAPER_STALE_SEGMENTS + 2) { turn ->
            val claim = checkNotNull(scheduler.claim(0) { it == 2 })
            val violation = 100.0 / (turn + 1)
            val stats = SolveStats(ls = LocalSearchStats(moves = SumResult((turn + 1) * 10.0),
                incumbentViolation = violation))
            scheduler.settle(claim, stats, newSearch = turn == 0, work = claim.sliceWork, failed = false,
                initializationCancelled = false)
            if (turn == INCOMPLETE_TAPER_STALE_SEGMENTS + 1) {
                scheduler.paused(claim, openingConsumedSlice = true, noMoves = false)
            }
            scheduler.finish(claim, 0L)
        }
        scheduler.endFeasibilityCoverage()

        val next = checkNotNull(scheduler.claim(0))

        assertEquals(2, next.arm)
    }
}
