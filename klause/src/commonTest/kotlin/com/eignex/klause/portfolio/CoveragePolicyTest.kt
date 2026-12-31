package com.eignex.klause.portfolio

import com.eignex.klause.lp.LpStatsSink
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.stats.LocalSearchStats
import com.eignex.klause.stats.LpRouteSolveStats
import com.eignex.klause.stats.LpStats
import com.eignex.klause.stats.RunStats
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
    private fun runPreIncumbentMip(
        lpProductive: Boolean,
        activeLs: Boolean,
        minShares: DoubleArray,
        mode: String? = null,
    ): LongArray {
        val clock = TestTimeSource()
        val elapsed = LongArray(3)
        val slices = IntArray(3)
        fun tick(arm: Int) {
            slices[arm]++
            elapsed[arm] += 100L
            clock += 100.milliseconds
        }
        val lpSearch = statsSearch(onSlice = { tick(0) }) {
            when (mode) {
                null -> SolveStats(
                    run = RunStats(backend = "bnb"),
                    search = SearchStats(nodes = SumResult(slices[0].toDouble())),
                    lp = LpStats(
                        nodePasses = SumResult(slices[0].toDouble()),
                        solves = SumResult((slices[0] * 2).toDouble()),
                        pruned = SumResult(if (lpProductive) slices[0].toDouble() else 0.0),
                        rootBound = if (lpProductive) 10.0 + slices[0] else 10.0,
                        nodeRoute = LpRouteSolveStats(pivots = SumResult(slices[0] * 50.0)),
                    ),
                )

                else -> SolveStats(
                    run = RunStats(backend = if (mode == "cp-stalled") "backtrack" else "bnb"),
                    search = SearchStats(nodes = SumResult(if (mode ==
                        "bnb-active-dive") slices[0].toDouble() else 1.0)),
                    lp = LpStats(
                        nodePasses = SumResult(slices[0].toDouble()),
                        solves = SumResult(if (mode == "bnb-stalled") 1.0 else (slices[0] * 2).toDouble()),
                        pruned = SumResult(1.0),
                        rootBound = 10.0,
                        nodeRoute = LpRouteSolveStats(pivots = SumResult(slices[0] * 50.0)),
                    ),
                )
            }
        }
        val lsSearch = statsSearch(onSlice = { tick(2) }) {
            SolveStats(
                ls = LocalSearchStats(
                    moves = SumResult(slices[2] * 10.0),
                    incumbentViolation = if (activeLs) 1_000.0 * 0.85.pow(slices[2]) else 1_000.0,
                ),
            )
        }
        val workers = listOf(
            trackingWorker("bt/lp-default", 0, lpSearch).also { it.backtrackArm = BacktrackArm.LpDefault },
            trackingWorker("bt/satOptimized", 1, statsSearch(onSlice = { tick(1) }))
                .also { it.backtrackArm = BacktrackArm.SatOptimized },
            if (mode == null) lsWorker("ls/cbls", 2, lsSearch)
            else trackingWorker("ls/cbls", 2, statsSearch(onSlice = { tick(2) }))
                .also { it.family = ArmFamily.LocalSearch },
        )
        Portfolio(
            workers, fixedBandit(3, 1), reseedStaleThreshold = 0, profile = mipOptProfile, minShares = minShares,
        ).also { it.runTimeSource = clock }.use { it.minimize(ExecutionControl { elapsed.sum() >= 12_000L }) }
        return elapsed
    }

    @Test
    fun `slow opening LP and unused root cuts should lend pre feasibility reservation past opening probes`() {
        for (case in listOf("within-probe", "opening-stalled", "unused-cuts", "used-cuts")) {
            val arms = listOf(
                SchedulingArm(ArmFamily.Backtrack, setOf(Signal.CutUses), backtrackArm = BacktrackArm.LpDefault),
                SchedulingArm(ArmFamily.Backtrack, emptySet(), backtrackArm = BacktrackArm.SatOptimized),
                SchedulingArm(ArmFamily.LocalSearch, emptySet()),
                SchedulingArm(ArmFamily.LocalSearch, emptySet()),
            )
            val scheduler = testScheduler(
                arms,
                hasResumableSearch = false,
                minShares = doubleArrayOf(LINEAR_MIP_LP_SHARE, 0.0, 0.0, 0.0),
            )
            val lp = LpStatsSink().also {
                if (case == "unused-cuts" || case == "used-cuts") {
                    it.observeSolve()
                    it.observeCuts(4)
                }
                it.observeWork(100_000L)
            }.snapshot()
            repeat(if (case == "within-probe") 1 else arms.size + 1) {
                val claim = checkNotNull(scheduler.claim(0))
                val stats = if (claim.arm == 0) SolveStats(lp = lp) else null
                if (case == "used-cuts" && claim.arm == 0) scheduler.credit(0, Signal.CutUses, 1.0)
                scheduler.settle(claim, stats, claim.initialProbe, claim.sliceWork, false, false)
                scheduler.finish(claim, 0L)
            }
            val expectedArm = if (case == "opening-stalled" || case == "unused-cuts") 1 else 0
            assertEquals(expectedArm, checkNotNull(scheduler.claim(0)).arm, "case=$case")
        }
    }

    @Test
    fun `stalled incomplete arms should taper during optimality and unsat proofs`() {
        for (mode in listOf("opt-ls-alns", "opt-bt-improving", "unsat-single", "unsat-plateau", "unsat-multi-ls")) {
            val clock = TestTimeSource()
            val count = if (mode == "opt-ls-alns" || mode == "unsat-multi-ls") 3 else 2
            val elapsed = LongArray(count)
            val slices = IntArray(count)
            fun tick(arm: Int) {
                slices[arm]++
                elapsed[arm] += 100L
                clock += 100.milliseconds
            }
            val bt = statsSearch(
                offers = {
                    when (mode) {
                        "opt-ls-alns" -> it == 0
                        "opt-bt-improving" -> it % 2 == 0
                        else -> false
                    }
                },
                onSlice = { tick(0) },
            ) {
                if (mode ==
                    "opt-ls-alns") SolveStats(search = SearchStats(glueClauses = SumResult(slices[0].toDouble())))
                else SolveStats.EMPTY
            }
            fun stalledLs(arm: Int, init: Double, plateau: Double) = statsSearch(onSlice = { tick(arm) }) {
                SolveStats(
                    ls = LocalSearchStats(
                        moves = SumResult(slices[arm] * 10.0),
                        incumbentViolation = if (slices[arm] <= 1) init else plateau,
                    ),
                )
            }
            val workers = buildList {
                add(trackingWorker("bt", 0, bt).also { it.restartingSearch = true })
                when (mode) {
                    "opt-ls-alns" -> {
                        add(trackingWorker("ls", 1, statsSearch(onSlice = { tick(1) })).also {
                            it.family =
                                ArmFamily.LocalSearch
                        })
                        add(trackingWorker("alns", 2, statsSearch(onSlice = { tick(2) })).also {
                            it.family = ArmFamily.Lns
                            it.improvementOnly = true
                        })
                    }

                    "unsat-plateau" -> add(lsWorker("ls", 1, stalledLs(1, 1_000.0, 500.0)))
                    "unsat-multi-ls" -> {
                        add(lsWorker("ls/cbls", 1, stalledLs(1, 1_000.0, 500.0)))
                        add(lsWorker("ls/ils-basin", 2, stalledLs(2, 600.0, 600.0)))
                    }

                    else -> add(
                        trackingWorker("ls", 1, statsSearch(onSlice = { tick(1) })).also {
                            it.family =
                                ArmFamily.LocalSearch
                        },
                    )
                }
            }
            val profile = if (mode.startsWith("unsat")) cpSatProfile else null
            val result = Portfolio(workers, fixedBandit(count, 1), reseedStaleThreshold = 0, profile = profile)
                .also { it.runTimeSource = clock }
                .use { it.minimize(ExecutionControl { elapsed.sum() >= 20_000L }) }

            if (mode.startsWith("opt")) assertIs<MinimizeResult.BestFound>(result)
            else assertIs<MinimizeResult.Unknown>(result)
            val incomplete = elapsed.drop(1).sum()
            val ratio = if (mode == "unsat-multi-ls") 5 else 7
            assertTrue(elapsed[0] > ratio * incomplete, "mode=$mode complete=${elapsed[0]} incomplete=$incomplete")
            assertTrue(elapsed.drop(1).all { it > 0L }, "mode=$mode")
        }
    }

    @Test
    fun `incomplete arm tapering should reset once improvements resume`() {
        val clock = TestTimeSource()
        val slices = IntArray(2)
        val stallTurns = INCOMPLETE_TAPER_STALE_SEGMENTS + 2
        var completeAfter = 0
        var incompleteAfter = 0
        val workers = listOf(
            trackingWorker("bt", 0, statsSearch({ it == 0 }, 1_000.0, {
                slices[0]++
                if (slices[1] > stallTurns) completeAfter++
                clock += 100.milliseconds
            })).also { it.restartingSearch = true },
            trackingWorker("ls", 1, statsSearch({ it >= stallTurns }, 500.0, {
                slices[1]++
                if (slices[1] > stallTurns) incompleteAfter++
                clock += 100.milliseconds
            })).also { it.family = ArmFamily.LocalSearch },
        )

        val result = Portfolio(workers, fixedBandit(2, 1), reseedStaleThreshold = 0)
            .also { it.runTimeSource = clock }
            .use { it.minimize(ExecutionControl { incompleteAfter >= 20 || slices.sum() >= 300 }) }

        assertTrue(assertIs<MinimizeResult.BestFound>(result).objectiveValue < 490.0)
        assertTrue(incompleteAfter > 2 * completeAfter, "after=$incompleteAfter vs $completeAfter")
    }

    @Test
    fun `violation progress before feasibility should keep local search untapered`() {
        for (withGlue in listOf(false, true)) {
            val clock = TestTimeSource()
            val elapsed = LongArray(2)
            val slices = IntArray(2)
            val btStep = if (withGlue) 500L else 100L
            val bt = statsSearch(onSlice = {
                slices[0]++
                elapsed[0] += btStep
                clock += btStep.milliseconds
            }) {
                if (withGlue) SolveStats(search = SearchStats(glueClauses = SumResult(slices[0] * 100.0)))
                else SolveStats.EMPTY
            }
            val ls = statsSearch(onSlice = {
                slices[1]++
                elapsed[1] += 100L
                clock += 100.milliseconds
            }) {
                SolveStats(
                    ls = LocalSearchStats(
                        moves = SumResult(slices[1] * 10.0),
                        incumbentViolation = 1_000.0 * (if (withGlue) 0.9 else 0.5).pow(slices[1]),
                    ),
                )
            }
            val workers = listOf(
                trackingWorker("bt", 0, bt).also { if (withGlue) it.restartingSearch = true },
                lsWorker("ls", 1, ls),
            )
            val budget = if (withGlue) 20_000L else 10_000L
            Portfolio(workers, fixedBandit(2, if (withGlue) 0 else 1), reseedStaleThreshold = 0)
                .also { it.runTimeSource = clock }
                .use { it.minimize(ExecutionControl { elapsed.sum() >= budget }) }

            val floor = if (withGlue) 0.20 else 0.33
            assertTrue(elapsed[1] >= elapsed.sum() * floor, "withGlue=$withGlue ls=${elapsed[1]}/${elapsed.sum()}")
        }
    }

    @Test
    fun `stalled incomplete arms should taper in work scheduled runs`() {
        val work = LongArray(3)
        val workers = listOf(
            trackingWorker("bt", 0, statsSearch({ it == 0 }, onSlice = { work[0]++ })).also {
                it.restartingSearch = true
            },
            trackingWorker("ls", 1, statsSearch(onSlice = { work[1]++ })).also { it.family = ArmFamily.LocalSearch },
            trackingWorker("alns", 2, statsSearch(onSlice = { work[2]++ })).also {
                it.family = ArmFamily.Lns
                it.improvementOnly = true
            },
        )
        Portfolio(
            workers, fixedBandit(3, 1), reseedStaleThreshold = 0,
            baseSliceWork = 1, maxSliceWork = 1, diagnostics = PortfolioDiagnostics(200),
        ).also { it.runTimeSource = TestTimeSource() }.use { it.minimize() }

        val incomplete = work[1] + work[2]
        assertTrue(work[0] > 4 * incomplete, "complete=${work[0]} incomplete=$incomplete")
        assertTrue(incomplete > 0L)
    }

    @Test
    fun `non restarting proof worker should receive expanded share after incomplete arms taper`() {
        val clock = TestTimeSource()
        val elapsed = LongArray(3)
        fun tick(arm: Int) {
            elapsed[arm] += 100L
            clock += 100.milliseconds
        }
        val workers = listOf(
            trackingWorker("restarting", 0, statsSearch({ it == 0 }, onSlice = { tick(0) }))
                .also { it.restartingSearch = true },
            trackingWorker("retained", 1, statsSearch(onSlice = { tick(1) })),
            trackingWorker("ls", 2, statsSearch(onSlice = { tick(2) })).also { it.family = ArmFamily.LocalSearch },
        )
        Portfolio(workers, fixedBandit(3, 2), reseedStaleThreshold = 0)
            .also { it.runTimeSource = clock }
            .use { it.minimize(ExecutionControl { elapsed.sum() >= 20_000L }) }

        val postIncumbent = elapsed.sum() - 100L
        assertTrue(elapsed[1] > postIncumbent * 0.35, "retained=${elapsed[1]}")
        assertTrue(elapsed[2] < postIncumbent * 0.20, "incomplete=${elapsed[2]}")
    }

    @Test
    fun `stalled incomplete arm should keep running when complete peer is busy`() {
        val arms = listOf(
            SchedulingArm(ArmFamily.Backtrack, emptySet(), restartingSearch = true),
            SchedulingArm(ArmFamily.LocalSearch, emptySet()),
            SchedulingArm(ArmFamily.LocalSearch, emptySet()),
        )
        val busy = BooleanArray(3)
        val busyScheduler = testScheduler(arms, lanes = 2, busy = busy, pickArm = 1)
        busyScheduler.endFeasibilityCoverage()
        busyScheduler.incumbentImproved(0)
        busyScheduler.startImprovementPhase()
        repeat(INCOMPLETE_TAPER_STALE_SEGMENTS + 3) { turn -> busyScheduler.runTurn(1, newSearch = turn == 0) }
        busyScheduler.runTurn(2, newSearch = true)
        busy[0] = true
        assertTrue(checkNotNull(busyScheduler.claim(1)).arm in 1..2)
    }

    @Test
    fun `stalled incomplete arm should wake unprobed incomplete peers`() {
        val arms = listOf(
            SchedulingArm(ArmFamily.Backtrack, emptySet(), restartingSearch = true),
            SchedulingArm(ArmFamily.LocalSearch, emptySet()),
            SchedulingArm(ArmFamily.LocalSearch, emptySet()),
        )
        val unprobedScheduler = testScheduler(arms, lanes = 2, pickArm = 1)
        unprobedScheduler.runTurn(0, newSearch = true)
        unprobedScheduler.endFeasibilityCoverage()
        unprobedScheduler.incumbentImproved(0)
        unprobedScheduler.startImprovementPhase()
        repeat(INCOMPLETE_TAPER_STALE_SEGMENTS + 2) { turn -> unprobedScheduler.runTurn(1, newSearch = turn == 0) }
        assertEquals(2, checkNotNull(unprobedScheduler.claim(0)).arm)
    }

    @Test
    fun `opening incomplete segment with search work should count toward tapering`() {
        for (searchedAfterPrep in listOf(false, true)) {
            val arms = listOf(
                SchedulingArm(ArmFamily.Backtrack, emptySet(), restartingSearch = true),
                SchedulingArm(ArmFamily.LocalSearch, emptySet()),
            )
            val scheduler = testScheduler(arms, pickArm = 1)
            repeat(FAST_START_COMPLETE_PROBES) { turn -> scheduler.runTurn(0, newSearch = turn == 0) }
            repeat(INCOMPLETE_TAPER_STALE_SEGMENTS) { turn ->
                scheduler.runTurn(
                    1,
                    newSearch = turn == 0,
                    work = if (turn == 0 && !searchedAfterPrep) 0L else null,
                    preparing = turn == 0,
                    afterSettle = {
                        if (turn == INCOMPLETE_TAPER_STALE_SEGMENTS - 1) {
                            scheduler.paused(it, openingConsumedSlice = true, noMoves = false)
                        }
                    },
                )
            }
            scheduler.endFeasibilityCoverage()
            assertEquals(if (searchedAfterPrep) 0 else 1, checkNotNull(scheduler.claim(0)).arm)
        }
    }

    @Test
    fun `stalled pre incumbent walk should yield while a catching up peer stays untapered until it stalls`() {
        for (peerImproves in listOf(true, false)) {
            val arms = listOf(
                SchedulingArm(ArmFamily.Backtrack, emptySet(), restartingSearch = true),
                SchedulingArm(ArmFamily.LocalSearch, COUNTED_SIGNALS),
                SchedulingArm(ArmFamily.LocalSearch, COUNTED_SIGNALS),
            )
            val scheduler = testScheduler(arms, pickArm = 2)
            repeat(FAST_START_COMPLETE_PROBES) { turn -> scheduler.runTurn(0, newSearch = turn == 0) }
            val leaderStats = SolveStats(ls = LocalSearchStats(moves = SumResult(10.0), incumbentViolation = 10.0))
            repeat(INCOMPLETE_TAPER_STALE_SEGMENTS) { turn -> scheduler.runTurn(1, leaderStats, newSearch = turn == 0) }
            scheduler.runTurn(
                2,
                SolveStats(ls = LocalSearchStats(moves = SumResult(10.0), incumbentViolation = 100.0)),
                newSearch = true,
                afterSettle = { scheduler.paused(it, openingConsumedSlice = true, noMoves = false) },
            )
            scheduler.endFeasibilityCoverage()

            val followUp = checkNotNull(scheduler.claim(0))
            assertEquals(2, followUp.arm)
            val followUpStats = SolveStats(
                ls = LocalSearchStats(moves = SumResult(20.0), incumbentViolation = if (peerImproves) 50.0 else 100.0),
            )
            scheduler.settle(followUp, followUpStats, false, followUp.sliceWork, false, false)
            scheduler.paused(followUp, openingConsumedSlice = true, noMoves = false)
            scheduler.finish(followUp, 0L)

            assertEquals(if (peerImproves) 2 else 0, checkNotNull(scheduler.claim(0)).arm, "peerImproves=$peerImproves")
        }
    }

    @Test
    fun `stalled zero reward companion arms should yield reserved shares before and after incumbent`() {
        for (postIncumbent in listOf(false, true)) {
            val arms = listOf(
                SchedulingArm(ArmFamily.Backtrack, emptySet(), restartingSearch = true),
                SchedulingArm(ArmFamily.Lns, COUNTED_SIGNALS),
            )
            val shares = doubleArrayOf(0.0, 0.3)
            val scheduler = testScheduler(
                arms,
                minShares = if (postIncumbent) shares else doubleArrayOf(),
                preIncumbentShares = if (postIncumbent) doubleArrayOf() else shares,
                pickArm = 1,
            )
            repeat(FAST_START_COMPLETE_PROBES) { turn -> scheduler.runTurn(0, newSearch = turn == 0) }
            if (postIncumbent) {
                scheduler.endFeasibilityCoverage()
                scheduler.incumbentImproved(0)
                scheduler.startImprovementPhase()
            }
            repeat(INCOMPLETE_TAPER_STALE_SEGMENTS + 2) { turn -> scheduler.runTurn(1, newSearch = turn == 0) }
            if (!postIncumbent) scheduler.endFeasibilityCoverage()

            assertEquals(0, checkNotNull(scheduler.claim(0)).arm, "postIncumbent=$postIncumbent")
        }
    }

    @Test
    fun `strongly reserved zero reward complete peer should lend share and reclaim when rewarded`() {
        for (improvingLs in listOf(false, true)) {
            fun companionElapsed(btRewarded: Boolean): Long {
                val clock = TestTimeSource()
                val elapsed = LongArray(2)
                var btSlices = 0
                val step = if (improvingLs) 200L else 100L
                val bt = statsSearch(
                    offers = { !improvingLs && it == 0 },
                    onSlice = {
                        btSlices++
                        elapsed[0] += step
                        clock += step.milliseconds
                    },
                ) {
                    if (btRewarded && btSlices > 1) {
                        SolveStats(search = SearchStats(glueClauses = SumResult((btSlices - 1).toDouble())))
                    } else {
                        SolveStats.EMPTY
                    }
                }
                val companion = trackingWorker(
                    if (improvingLs) "ls/cbls-polish" else "alns",
                    1,
                    statsSearch({ improvingLs }, 1_000.0, {
                        elapsed[1] += step
                        clock += step.milliseconds
                    }),
                ).also {
                    it.family = if (improvingLs) ArmFamily.LocalSearch else ArmFamily.Lns
                    it.startAfterIncumbent = !improvingLs
                }
                val workers = listOf(
                    trackingWorker("bt", 0, bt).also { it.restartingSearch = !improvingLs },
                    companion,
                )
                Portfolio(
                    workers, fixedBandit(2, 1), reseedStaleThreshold = 0,
                    minShares = doubleArrayOf(ROUTE_COMPLETE_SHARE, 0.0),
                ).also { it.runTimeSource = clock }.use { it.minimize(ExecutionControl { elapsed.sum() >= 20_000L }) }
                return elapsed[1]
            }

            val unrewarded = companionElapsed(btRewarded = false)
            val rewarded = companionElapsed(btRewarded = true)
            assertTrue(unrewarded > 2 * rewarded, "improvingLs=$improvingLs unrewarded=$unrewarded rewarded=$rewarded")
        }
    }

    @Test
    fun `productive reserved lp should exceed minimum share while stagnant lp stays capped`() {
        val reserved = doubleArrayOf(LINEAR_MIP_LP_SHARE, 0.0, 0.0)
        for (lpProductive in listOf(false, true)) {
            val elapsed = runPreIncumbentMip(lpProductive = lpProductive, activeLs = false, minShares = reserved)
            val total = elapsed.sum()
            assertTrue(elapsed[1] > 0L)
            if (lpProductive) {
                assertTrue(elapsed[0] > total * 0.65 && elapsed[0] > elapsed[1] * 4)
            } else {
                assertTrue(elapsed[0] <= total * 0.55 && elapsed[1] >= total * 0.25)
            }
        }
    }

    @Test
    fun `productive reserved lp should preserve active local search share`() {
        val reserved = doubleArrayOf(LINEAR_MIP_LP_SHARE, 0.0, 0.0)
        val withActiveLs = runPreIncumbentMip(lpProductive = true, activeLs = true, minShares = reserved)
        assertTrue(withActiveLs[0] >= withActiveLs.sum() * 0.60 && withActiveLs[2] >= withActiveLs.sum() * 0.18)
    }

    @Test
    fun `unreserved lp should remain balanced against peer backtrack arms`() {
        val unreserved = runPreIncumbentMip(lpProductive = true, activeLs = false, minShares = doubleArrayOf())
        assertTrue(unreserved[1] * 4 >= unreserved[0] * 3)
    }

    @Test
    fun `slow reserved lp should lose pre incumbent preference even after earlier lp evidence`() {
        for (preIncumbentOnly in listOf(false, true)) {
            for (stalled in listOf(false, true)) {
                val arms = listOf(
                    SchedulingArm(ArmFamily.Backtrack, setOf(Signal.CutUses), backtrackArm = BacktrackArm.LpDefault),
                    SchedulingArm(ArmFamily.Backtrack, emptySet(), backtrackArm = BacktrackArm.SatOptimized),
                    SchedulingArm(ArmFamily.LocalSearch, emptySet()),
                )
                val shares = doubleArrayOf(LINEAR_MIP_LP_SHARE, 0.0, 0.0)
                val scheduler = testScheduler(
                    arms,
                    minShares = if (preIncumbentOnly) doubleArrayOf() else shares,
                    preIncumbentShares = if (preIncumbentOnly) shares else doubleArrayOf(),
                )
                val openingLp = LpStatsSink().also {
                    it.observeSolve()
                    it.observeWork(100_000L)
                }.snapshot()
                val secondLp = LpStatsSink().also {
                    it.observeSolve()
                    it.observeWork(100_000L)
                    if (!stalled) it.observePrune()
                }.snapshot()
                repeat(3) { turn ->
                    val claim = checkNotNull(scheduler.claim(0))
                    val stats = when {
                        claim.arm != 0 -> null
                        turn == 0 -> SolveStats(lp = openingLp)
                        else -> SolveStats(lp = secondLp)
                    }
                    if (turn == 0 && claim.arm == 0) scheduler.credit(0, Signal.CutUses, 1.0)
                    scheduler.settle(claim, stats, claim.initialProbe, claim.sliceWork, false, false)
                    scheduler.finish(claim, 0L)
                }
                assertEquals(if (stalled) 1 else 0, checkNotNull(scheduler.claim(0)).arm)
            }
        }
    }

    @Test
    fun `reserved lp that stalls after an early prune should expire preference on real column profiles`() {
        val reserved = doubleArrayOf(LINEAR_MIP_LP_SHARE, 0.0, 0.0)
        for (mode in listOf("cp-stalled", "bnb-stalled", "bnb-active-dive")) {
            val elapsed = runPreIncumbentMip(lpProductive = false, activeLs = false, minShares = reserved, mode = mode)
            val total = elapsed.sum()
            if (mode == "bnb-active-dive") {
                assertTrue(elapsed[0] > total * 0.65, "mode=$mode lp=${elapsed[0]}/$total")
            } else {
                assertTrue(elapsed[0] <= total * 0.58 && elapsed[1] >= total * 0.22, "mode=$mode")
            }
        }
    }
}
