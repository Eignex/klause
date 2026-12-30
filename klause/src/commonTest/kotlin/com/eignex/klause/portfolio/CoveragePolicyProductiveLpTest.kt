package com.eignex.klause.portfolio

import com.eignex.klause.engine.ResumableSearch
import com.eignex.klause.lp.LpStatsSink
import com.eignex.klause.stats.LocalSearchStats
import com.eignex.klause.stats.LpRouteSolveStats
import com.eignex.klause.stats.LpStats
import com.eignex.klause.stats.ProblemClass
import com.eignex.klause.stats.ProblemProfile
import com.eignex.klause.stats.RunStats
import com.eignex.klause.stats.SearchStats
import com.eignex.klause.stats.SolveStats
import com.eignex.klause.util.ExecutionControl
import com.eignex.kumulant.stat.summary.SumResult
import kotlin.math.pow
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue
import kotlin.time.Duration.Companion.milliseconds
import kotlin.time.TestTimeSource

class CoveragePolicyProductiveLpTest {
    private val mipProfile = ProblemProfile(
        ProblemClass.MixedInteger,
        optimizing = true,
        wide = false,
        scheduling = false,
    )

    private fun runPreIncumbentMip(
        lpProductive: Boolean,
        activeLs: Boolean,
        minShares: DoubleArray,
        totalMillis: Long = 12_000L,
    ): LongArray {
        val clock = TestTimeSource()
        val elapsed = LongArray(3)
        val slices = IntArray(3)
        val lpBase = ScriptedSearch({ false }) {
            slices[0]++
            elapsed[0] += 100L
            clock += 100.milliseconds
        }
        val lpSearch = object : ResumableSearch by lpBase {
            override val stats: SolveStats
                get() = SolveStats(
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
        }
        val satBase = ScriptedSearch({ false }) {
            slices[1]++
            elapsed[1] += 100L
            clock += 100.milliseconds
        }
        val lsBase = ScriptedSearch({ false }) {
            slices[2]++
            elapsed[2] += 100L
            clock += 100.milliseconds
        }
        val lsSearch = object : ResumableSearch by lsBase {
            override val stats: SolveStats
                get() = SolveStats(
                    ls = LocalSearchStats(
                        moves = SumResult(slices[2] * 10.0),
                        incumbentViolation = if (activeLs) 1_000.0 * 0.85.pow(slices[2]) else 1_000.0,
                    ),
                )
        }
        val workers = listOf(
            trackingWorker("bt/lp-default", 0, lpSearch).also { it.backtrackArm = BacktrackArm.LpDefault },
            trackingWorker("bt/satOptimized", 1, satBase).also { it.backtrackArm = BacktrackArm.SatOptimized },
            PortfolioWorker.ofMinimize(
                "ls/cbls",
                2,
                countsInstructions = true,
                resumable = { lsSearch },
            ) { _, _, _, _ ->
                error("the retained handle must resume")
            },
        )

        Portfolio(
            workers,
            fixedBandit(3, 1),
            reseedStaleThreshold = 0,
            profile = mipProfile,
            minShares = minShares,
        ).also { it.runTimeSource = clock }
            .use { it.minimize(ExecutionControl { elapsed.sum() >= totalMillis }) }
        return elapsed
    }

    @Test
    fun `productive reserved lp should exceed minimum share before first witness while keeping peer coverage`() {
        for (lpProductive in listOf(false, true)) {
            val elapsed = runPreIncumbentMip(
                lpProductive = lpProductive,
                activeLs = false,
                minShares = doubleArrayOf(LINEAR_MIP_LP_SHARE, 0.0, 0.0),
            )
            val total = elapsed.sum()

            assertTrue(elapsed[1] > 0L, "lpProductive=$lpProductive peer=${elapsed[1]}")
            if (lpProductive) {
                assertTrue(elapsed[0] > total * 0.65, "productive lp=${elapsed[0]} total=$total")
                assertTrue(elapsed[0] > elapsed[1] * 4, "productive lp=${elapsed[0]} peer=${elapsed[1]}")
            } else {
                assertTrue(elapsed[0] <= total * 0.55, "unproved lp=${elapsed[0]} total=$total")
                assertTrue(elapsed[1] >= total * 0.25, "unproved peer=${elapsed[1]} total=$total")
            }
        }
    }

    @Test
    fun `productive reserved lp should preserve active violation reducing local search feasibility floor`() {
        val elapsed = runPreIncumbentMip(
            lpProductive = true,
            activeLs = true,
            minShares = doubleArrayOf(LINEAR_MIP_LP_SHARE, 0.0, 0.0),
        )
        val total = elapsed.sum()

        assertTrue(elapsed[0] >= total * 0.60, "lp=${elapsed[0]} total=$total")
        assertTrue(elapsed[1] > 0L, "peer=${elapsed[1]} total=$total")
        assertTrue(elapsed[2] >= total * 0.18, "activeLs=${elapsed[2]} total=$total")
    }

    @Test
    fun `unreserved productive lp arm should keep balanced pre incumbent complete peer sharing`() {
        val elapsed = runPreIncumbentMip(
            lpProductive = true,
            activeLs = false,
            minShares = doubleArrayOf(),
        )

        assertTrue(elapsed[1] * 4 >= elapsed[0] * 3, "lp=${elapsed[0]} peer=${elapsed[1]}")
    }

    @Test
    fun `slow reserved lp should lose pre incumbent preference even after earlier lp evidence`() {
        val limits = SliceLimits(1, 10, 10, 100, 1.5)
        for (preIncumbentOnly in listOf(false, true)) {
            for (stalled in listOf(false, true)) {
                val arms = listOf(
                    SchedulingArm(ArmFamily.Backtrack, setOf(Signal.CutUses), backtrackArm = BacktrackArm.LpDefault),
                    SchedulingArm(ArmFamily.Backtrack, emptySet(), backtrackArm = BacktrackArm.SatOptimized),
                    SchedulingArm(ArmFamily.LocalSearch, emptySet()),
                )
                val roster = SchedulingRoster(
                    arms,
                    Array(arms.size) { ArmSnapshot(hasResumableSearch = true) },
                    BooleanArray(arms.size),
                    BooleanArray(arms.size),
                )
                val shares = doubleArrayOf(LINEAR_MIP_LP_SHARE, 0.0, 0.0)
                val settings = SchedulerSettings(
                    limits,
                    TestTimeSource(),
                    lanes = 1,
                    workScheduled = true,
                    minShares = if (preIncumbentOnly) doubleArrayOf() else shares,
                    preIncumbentShares = if (preIncumbentOnly) shares else doubleArrayOf(),
                )
                val scheduler = PortfolioScheduler(roster, settings, fixedBandit(arms.size, 0))
                val openingLp = LpStatsSink().also {
                    it.observeSolve()
                    it.observeWork(100_000L)
                }.snapshot()
                val secondLp = LpStatsSink().also {
                    it.observeSolve()
                    it.observeWork(100_000L)
                    if (!stalled) it.observePrune()
                }.snapshot()

                // Turn 0 establishes LP evidence via shared cut use; turn 1 either keeps pruning or stalls.
                // After arm 1's probe on turn 2, arm 0 exceeds its 50% share, so the stagger turn tests preference.
                repeat(3) { turn ->
                    val claim = checkNotNull(scheduler.claim(0))
                    val stats = when {
                        claim.arm != 0 -> null
                        turn == 0 -> SolveStats(lp = openingLp)
                        else -> SolveStats(lp = secondLp)
                    }
                    if (turn == 0 && claim.arm == 0) scheduler.credit(0, Signal.CutUses, 1.0)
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

                val expected = if (stalled) 1 else 0
                assertEquals(
                    expected,
                    checkNotNull(scheduler.claim(0)).arm,
                    "preIncumbentOnly=$preIncumbentOnly stalled=$stalled",
                )
            }
        }
    }

    @Test
    fun `reserved lp that stalls after an early prune should expire preference on real column profiles`() {
        for (mode in listOf("cp-stalled", "bnb-stalled", "bnb-active-dive")) {
            val clock = TestTimeSource()
            val elapsed = LongArray(3)
            val slices = IntArray(3)
            val lpBase = ScriptedSearch({ false }) {
                slices[0]++
                elapsed[0] += 100L
                clock += 100.milliseconds
            }
            val lpSearch = object : ResumableSearch by lpBase {
                override val stats: SolveStats
                    get() = SolveStats(
                        run = RunStats(backend = if (mode == "cp-stalled") "backtrack" else "bnb"),
                        search = SearchStats(
                            nodes = SumResult(if (mode == "bnb-active-dive") slices[0].toDouble() else 1.0),
                        ),
                        lp = LpStats(
                            nodePasses = SumResult(slices[0].toDouble()),
                            solves = SumResult(if (mode == "bnb-stalled") 1.0 else (slices[0] * 2).toDouble()),
                            pruned = SumResult(1.0),
                            rootBound = 10.0,
                            nodeRoute = LpRouteSolveStats(pivots = SumResult(slices[0] * 50.0)),
                        ),
                    )
            }
            val workers = listOf(
                trackingWorker("bt/lp-default", 0, lpSearch).also { it.backtrackArm = BacktrackArm.LpDefault },
                trackingWorker("bt/satOptimized", 1, ScriptedSearch({ false }) {
                    slices[1]++
                    elapsed[1] += 100L
                    clock += 100.milliseconds
                }).also { it.backtrackArm = BacktrackArm.SatOptimized },
                trackingWorker("ls/cbls", 2, ScriptedSearch({ false }) {
                    slices[2]++
                    elapsed[2] += 100L
                    clock += 100.milliseconds
                }).also { it.family = ArmFamily.LocalSearch },
            )

            Portfolio(
                workers,
                fixedBandit(3, 1),
                reseedStaleThreshold = 0,
                profile = mipProfile,
                minShares = doubleArrayOf(LINEAR_MIP_LP_SHARE, 0.0, 0.0),
            ).also { it.runTimeSource = clock }
                .use { it.minimize(ExecutionControl { elapsed.sum() >= 12_000L }) }

            val total = elapsed.sum()
            if (mode == "bnb-active-dive") {
                assertTrue(elapsed[0] > total * 0.65, "mode=$mode lp=${elapsed[0]} total=$total")
            } else {
                assertTrue(elapsed[0] <= total * 0.58, "mode=$mode lp=${elapsed[0]} total=$total")
                assertTrue(elapsed[1] >= total * 0.22, "mode=$mode peer=${elapsed[1]} total=$total")
            }
        }
    }
}
