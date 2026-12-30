package com.eignex.klause.portfolio

import com.eignex.klause.engine.ResumableSearch
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.stats.LpRouteSolveStats
import com.eignex.klause.stats.LpStats
import com.eignex.klause.stats.ProblemClass
import com.eignex.klause.stats.ProblemProfile
import com.eignex.klause.stats.RunStats
import com.eignex.klause.stats.SolveStats
import com.eignex.klause.util.ExecutionControl
import com.eignex.kumulant.stat.summary.SumResult
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNull
import kotlin.test.assertTrue
import kotlin.time.Duration.Companion.milliseconds
import kotlin.time.TestTimeSource

class PortfolioSchedulerLpRetirementTest {
    private val limits = SliceLimits(1, 10, 10, 100, 1.5)
    private val cpProfile = ProblemProfile(ProblemClass.FiniteCp, optimizing = true, wide = false, scheduling = false)

    private fun schedulerFor(
        arms: List<SchedulingArm>,
        preparing: Boolean = false,
        retired: BooleanArray = BooleanArray(arms.size),
        minShares: DoubleArray = doubleArrayOf(),
        profile: ProblemProfile? = cpProfile,
    ): PortfolioScheduler {
        val snap = Array(arms.size) { ArmSnapshot(preparationPending = preparing, hasResumableSearch = true) }
        val roster = SchedulingRoster(arms, snap, BooleanArray(arms.size), retired)
        val settings = SchedulerSettings(
            limits,
            TestTimeSource(),
            lanes = 1,
            workScheduled = true,
            profile = profile,
            minShares = minShares,
        )
        return PortfolioScheduler(roster, settings, fixedBandit(arms.size, 0))
    }

    private fun runTurn(
        scheduler: PortfolioScheduler,
        stats: SolveStats,
        newSearch: Boolean,
        work: Long = 10L,
        preparing: Boolean = false,
        creditSignal: Signal? = null,
    ): SegmentSettlement {
        val claim = checkNotNull(scheduler.claim(0) { it == 0 })
        claim.preparing = preparing
        if (creditSignal != null) scheduler.credit(0, creditSignal, 1.0)
        val settlement = scheduler.settle(
            claim,
            stats,
            newSearch = newSearch,
            work = work,
            failed = false,
            initializationCancelled = false,
        )
        scheduler.finish(claim, 0L)
        return settlement
    }

    @Test
    fun `unproductive native bnb arm with static trivial bound should retire alongside a complete peer`() {
        val arms = listOf(
            SchedulingArm(ArmFamily.Backtrack, setOf(Signal.Floor), backtrackArm = BacktrackArm.LpDefault),
            SchedulingArm(ArmFamily.Backtrack, setOf(Signal.Floor), backtrackArm = BacktrackArm.SatOptimized),
        )
        val scheduler = schedulerFor(arms)
        fun bnbStats(turn: Int) = SolveStats(
            run = RunStats(backend = "bnb"),
            lp = LpStats(
                nodePasses = SumResult((turn + 1).toDouble()),
                solves = SumResult((turn + 2).toDouble()),
                rootBound = 2.0,
                cuts = SumResult(4.0),
                nodeRoute = LpRouteSolveStats(pivots = SumResult((turn + 1) * 500.0)),
            ),
        )

        // Segment 0 establishes the root bound; the following three post-root segments make no bound or prune progress.
        assertNull(runTurn(scheduler, bnbStats(0), newSearch = true).retirement)
        assertNull(runTurn(scheduler, bnbStats(1), newSearch = false).retirement)
        assertNull(runTurn(scheduler, bnbStats(2), newSearch = false).retirement)
        val retired = runTurn(scheduler, bnbStats(3), newSearch = false)

        assertEquals(0, retired.retirement?.arm)
    }

    @Test
    fun `unproductive lp arm with zero pivot node solves should retire alongside a complete peer`() {
        val arms = listOf(
            SchedulingArm(ArmFamily.Backtrack, emptySet(), backtrackArm = BacktrackArm.LpDefault),
            SchedulingArm(ArmFamily.Backtrack, emptySet(), backtrackArm = BacktrackArm.SatOptimized),
        )
        val scheduler = schedulerFor(arms)
        fun zeroPivotStats(turn: Int) = SolveStats(
            lp = LpStats(
                nodePasses = SumResult((turn + 1) * 15.0),
                solves = SumResult((turn + 1) * 8.0),
                rootBound = -51.0,
                rootRoute = LpRouteSolveStats(passes = SumResult(3.0), pivots = SumResult(1400.0)),
                nodeRoute = LpRouteSolveStats(pivots = SumResult(0.0)),
            ),
        )

        assertNull(runTurn(scheduler, zeroPivotStats(0), newSearch = true).retirement)
        assertNull(runTurn(scheduler, zeroPivotStats(1), newSearch = false).retirement)
        assertNull(runTurn(scheduler, zeroPivotStats(2), newSearch = false).retirement)
        val retired = runTurn(scheduler, zeroPivotStats(3), newSearch = false)

        assertEquals(0, retired.retirement?.arm)
    }

    @Test
    fun `lp arm stalled in preparation with zero node passes should retire alongside a complete peer`() {
        val arms = listOf(
            SchedulingArm(ArmFamily.Backtrack, emptySet(), backtrackArm = BacktrackArm.LpDefault),
            SchedulingArm(ArmFamily.Backtrack, emptySet(), backtrackArm = BacktrackArm.SatOptimized),
        )
        val scheduler = schedulerFor(arms, preparing = true)
        val stalledPrep = SolveStats(
            lp = LpStats(
                rootRoute = LpRouteSolveStats(passes = SumResult(1.0), pivots = SumResult(1500.0)),
            ),
        )

        assertNull(runTurn(scheduler, stalledPrep, newSearch = true, work = 0L, preparing = true).retirement)
        assertNull(runTurn(scheduler, stalledPrep, newSearch = false, work = 0L, preparing = true).retirement)
        val retired = runTurn(scheduler, stalledPrep, newSearch = false, work = 0L, preparing = true)

        assertEquals(0, retired.retirement?.arm)
    }

    @Test
    fun `lp arm should stay active while producing prunes fixes backjumps bound progress or shared uses`() {
        val arms = listOf(
            SchedulingArm(
                ArmFamily.Backtrack,
                setOf(Signal.Floor, Signal.CutUses, Signal.BoundUses),
                backtrackArm = BacktrackArm.LpDefault,
            ),
            SchedulingArm(
                ArmFamily.Backtrack,
                setOf(Signal.Floor, Signal.CutUses, Signal.BoundUses),
                backtrackArm = BacktrackArm.SatOptimized,
            ),
        )
        val modes = listOf("prune", "fix", "backjump", "root-bound", "bnb-floor", "cut-use", "bound-use")
        for (mode in modes) {
            val scheduler = schedulerFor(arms)
            repeat(6) { turn ->
                val count = (turn + 1).toDouble()
                val stats = SolveStats(
                    run = RunStats(backend = if (mode == "bnb-floor") "bnb" else "backtrack"),
                    lp = LpStats(
                        nodePasses = SumResult(count),
                        solves = SumResult(count),
                        pruned = SumResult(if (mode == "prune") count else 0.0),
                        fixed = SumResult(if (mode == "fix") count else 0.0),
                        backjumps = SumResult(if (mode == "backjump") count else 0.0),
                        rootBound = if (mode == "root-bound") 10.0 + count else 2.0,
                        nodeRoute = LpRouteSolveStats(pivots = SumResult(count * 50.0)),
                    ),
                )
                val signal = when (mode) {
                    "bnb-floor" -> Signal.Floor
                    "cut-use" -> Signal.CutUses
                    "bound-use" -> Signal.BoundUses
                    else -> null
                }
                val settlement = runTurn(scheduler, stats, newSearch = turn == 0, creditSignal = signal)
                assertNull(settlement.retirement, "mode=$mode turn=$turn")
            }
        }
    }

    @Test
    fun `lp arm should never retire when sole complete arm reserved or solving continuous columns`() {
        val stalled = SolveStats(
            run = RunStats(backend = "bnb"),
            lp = LpStats(nodePasses = SumResult(1.0), solves = SumResult(1.0), rootBound = 2.0),
        )
        val scenarios = listOf(
            schedulerFor(
                listOf(
                    SchedulingArm(ArmFamily.Backtrack, emptySet(), backtrackArm = BacktrackArm.LpDefault),
                    SchedulingArm(ArmFamily.LocalSearch, emptySet()),
                ),
            ),
            schedulerFor(
                listOf(
                    SchedulingArm(ArmFamily.Backtrack, emptySet(), backtrackArm = BacktrackArm.LpDefault),
                    SchedulingArm(ArmFamily.Backtrack, emptySet(), backtrackArm = BacktrackArm.LpAggressive),
                ),
            ),
            schedulerFor(
                listOf(
                    SchedulingArm(ArmFamily.Backtrack, emptySet(), backtrackArm = BacktrackArm.LpDefault),
                    SchedulingArm(
                        ArmFamily.Backtrack,
                        emptySet(),
                        backtrackArm = BacktrackArm.SatOptimized,
                        permitsSourceProofs = false,
                    ),
                ),
            ),
            schedulerFor(
                listOf(
                    SchedulingArm(ArmFamily.Backtrack, emptySet(), backtrackArm = BacktrackArm.LpDefault),
                    SchedulingArm(ArmFamily.Backtrack, emptySet(), backtrackArm = BacktrackArm.SatOptimized),
                ),
                retired = booleanArrayOf(false, true),
            ),
            schedulerFor(
                listOf(
                    SchedulingArm(ArmFamily.Backtrack, emptySet(), backtrackArm = BacktrackArm.LpDefault),
                    SchedulingArm(ArmFamily.Backtrack, emptySet(), backtrackArm = BacktrackArm.SatOptimized),
                ),
                minShares = doubleArrayOf(LINEAR_MIP_LP_SHARE, 0.0),
            ),
            schedulerFor(
                listOf(
                    SchedulingArm(ArmFamily.Backtrack, emptySet(), backtrackArm = BacktrackArm.LpDefault),
                    SchedulingArm(ArmFamily.Backtrack, emptySet(), backtrackArm = BacktrackArm.SatOptimized),
                ),
                profile = ProblemProfile(
                    ProblemClass.MixedInteger,
                    optimizing = true,
                    wide = false,
                    scheduling = false,
                ),
            ),
        )

        for ((index, scheduler) in scenarios.withIndex()) {
            repeat(6) { turn ->
                val settlement = runTurn(scheduler, stalled, newSearch = turn == 0)
                assertNull(settlement.retirement, "scenario=$index turn=$turn")
            }
        }
    }

    @Test
    fun `unreserved csp lp arm should get post solve turns after finishing its first pivoting solve`() {
        val arms = listOf(
            SchedulingArm(ArmFamily.Backtrack, emptySet(), backtrackArm = BacktrackArm.LpDefault),
            SchedulingArm(ArmFamily.Backtrack, emptySet(), backtrackArm = BacktrackArm.SatOptimized),
        )
        val cspProfile = ProblemProfile(ProblemClass.FiniteCp, optimizing = false, wide = false, scheduling = false)
        val scheduler = schedulerFor(arms, preparing = true, profile = cspProfile)
        val stillOpening = SolveStats(
            run = RunStats(backend = "bnb"),
            lp = LpStats(rootRoute = LpRouteSolveStats(passes = SumResult(1.0), pivots = SumResult(500.0))),
        )
        val firstSolved = SolveStats(
            run = RunStats(backend = "bnb"),
            lp = LpStats(
                nodePasses = SumResult(1.0),
                solves = SumResult(1.0),
                nodeRoute = LpRouteSolveStats(pivots = SumResult(800.0)),
            ),
        )

        assertNull(runTurn(scheduler, stillOpening, newSearch = true, preparing = true).retirement)
        assertNull(runTurn(scheduler, stillOpening, newSearch = false, preparing = true).retirement)
        // Completing the first pivoting solve resets the unproductive streak on a satisfaction model.
        assertNull(runTurn(scheduler, firstSolved, newSearch = false, preparing = false).retirement)
        assertNull(runTurn(scheduler, firstSolved, newSearch = false, preparing = false).retirement)
        assertNull(runTurn(scheduler, firstSolved, newSearch = false, preparing = false).retirement)
        val retired = runTurn(scheduler, firstSolved, newSearch = false, preparing = false)

        assertEquals(0, retired.retirement?.arm)
    }

    @Test
    fun `reproducible portfolio should deterministically retire unproductive native bnb and keep complete peer`() {
        val countsByClock = listOf(1L, 750L).map { stepMillis ->
            val clock = TestTimeSource()
            val slices = IntArray(2)
            val bnbHandle = object : ResumableSearch {
                override val isDone: Boolean get() = false
                override var work: Long = 0L
                    private set
                override val stats: SolveStats
                    get() = SolveStats(
                        run = RunStats(backend = "bnb"),
                        lp = LpStats(
                            nodePasses = SumResult(slices[0].toDouble()),
                            solves = SumResult(slices[0].toDouble()),
                            rootBound = 2.0,
                            nodeRoute = LpRouteSolveStats(pivots = SumResult(slices[0] * 100.0)),
                        ),
                    )

                override fun runSlice(
                    global: ExecutionControl,
                    sliceMillis: Long,
                    sliceNodes: Long,
                    onIncumbent: (MinimizeResult.WithSample) -> Unit,
                ): MinimizeResult? {
                    slices[0]++
                    work += 10L
                    clock += stepMillis.milliseconds
                    return null
                }
            }
            val cpHandle = object : ResumableSearch {
                override val isDone: Boolean get() = false
                override var work: Long = 0L
                    private set
                override val stats: SolveStats get() = SolveStats.EMPTY
                override fun runSlice(
                    global: ExecutionControl,
                    sliceMillis: Long,
                    sliceNodes: Long,
                    onIncumbent: (MinimizeResult.WithSample) -> Unit,
                ): MinimizeResult? {
                    slices[1]++
                    work += 10L
                    clock += 2.milliseconds
                    return null
                }
            }
            val workers = listOf(
                PortfolioWorker.ofMinimize("bt/lp-default", 0, resumable = { bnbHandle }) { _, _, _, _ ->
                    error("resumable required")
                }.also { it.backtrackArm = BacktrackArm.LpDefault },
                PortfolioWorker.ofMinimize("bt/satOptimized", 1, resumable = { cpHandle }) { _, _, _, _ ->
                    error("resumable required")
                }.also { it.backtrackArm = BacktrackArm.SatOptimized },
            )

            Portfolio.thompson(
                workers,
                seed = 7L,
                baseSliceWork = 10L,
                maxSliceWork = 10L,
                sliceGrowth = 1.0,
                profile = cpProfile,
            ).also {
                it.reproducible = true
                it.runTimeSource = clock
            }.use {
                it.minimize(ExecutionControl { slices.sum() >= 12 })
            }
            slices.toList()
        }

        assertEquals(countsByClock[0], countsByClock[1])
        assertEquals(4, countsByClock[0][0])
        assertTrue(countsByClock[0][1] >= 8)
    }
}
