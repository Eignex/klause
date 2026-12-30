package com.eignex.klause.portfolio

import com.eignex.klause.engine.ResumableSearch
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.stats.LpRouteSolveStats
import com.eignex.klause.stats.LpStats
import com.eignex.klause.stats.ProblemClass
import com.eignex.klause.stats.ProblemProfile
import com.eignex.klause.stats.RunStats
import com.eignex.klause.stats.SearchStats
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
        stats: SolveStats?,
        newSearch: Boolean,
        arm: Int = 0,
        work: Long = 10L,
        preparing: Boolean = false,
        creditArm: Int? = null,
        creditSignal: Signal? = null,
    ): SegmentSettlement {
        val claim = checkNotNull(scheduler.claim(0) { it == arm })
        claim.preparing = preparing
        if (creditSignal != null) scheduler.credit(creditArm ?: arm, creditSignal, 1.0)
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
            search = SearchStats(nodes = SumResult((turn + 1).toDouble())),
            lp = LpStats(
                nodePasses = SumResult((turn + 1).toDouble()),
                solves = SumResult((turn + 2).toDouble()),
                rootBound = 2.0,
                cuts = SumResult(4.0),
                nodeRoute = LpRouteSolveStats(pivots = SumResult((turn + 1) * 500.0)),
            ),
        )

        assertNull(runTurn(scheduler, bnbStats(0), newSearch = true).retirement)
        repeat(LP_DECLINED_POST_ROOT_SEGMENTS - 1) { offset ->
            assertNull(runTurn(scheduler, bnbStats(offset + 1), newSearch = false).retirement)
        }
        val retired = runTurn(scheduler, bnbStats(LP_DECLINED_POST_ROOT_SEGMENTS), newSearch = false)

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
        repeat(LP_DECLINED_POST_ROOT_SEGMENTS - 1) { offset ->
            assertNull(runTurn(scheduler, zeroPivotStats(offset + 1), newSearch = false).retirement)
        }
        val retired = runTurn(scheduler, zeroPivotStats(LP_DECLINED_POST_ROOT_SEGMENTS), newSearch = false)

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

        repeat(LP_DECLINED_POST_ROOT_SEGMENTS - 1) { turn ->
            assertNull(runTurn(scheduler, stalledPrep, newSearch = turn == 0, work = 0L, preparing = true).retirement)
        }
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
            repeat(LP_DECLINED_POST_ROOT_SEGMENTS + 3) { turn ->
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
    fun `lp arm should stay active when idle peer settlements consume its shared cut or bound credit`() {
        for (signal in listOf(Signal.CutUses, Signal.BoundUses)) {
            val arms = listOf(
                SchedulingArm(ArmFamily.Backtrack, setOf(signal), backtrackArm = BacktrackArm.LpDefault),
                SchedulingArm(ArmFamily.Backtrack, setOf(signal), backtrackArm = BacktrackArm.SatOptimized),
            )
            val scheduler = schedulerFor(arms)
            val staticStats = SolveStats(
                run = RunStats(backend = "bnb"),
                search = SearchStats(nodes = SumResult(1.0)),
                lp = LpStats(nodePasses = SumResult(1.0), solves = SumResult(1.0), rootBound = 2.0),
            )

            repeat(LP_DECLINED_POST_ROOT_SEGMENTS + 3) { turn ->
                // Peer turn credits arm 0 while arm 0 is idle, so settleIdle drains the pending ledger entry first.
                runTurn(scheduler, null, newSearch = turn == 0, arm = 1, creditArm = 0, creditSignal = signal)
                val settlement = runTurn(scheduler, staticStats, newSearch = turn == 0, arm = 0)
                assertNull(settlement.retirement, "signal=$signal turn=$turn")
            }
        }
    }

    @Test
    fun `lp arm should never retire without an active proof capable non lp complete peer`() {
        val stalled = SolveStats(
            run = RunStats(backend = "bnb"),
            lp = LpStats(nodePasses = SumResult(1.0), solves = SumResult(1.0), rootBound = 2.0),
        )
        val peers = listOf(
            SchedulingArm(ArmFamily.LocalSearch, emptySet()) to false,
            SchedulingArm(ArmFamily.Backtrack, emptySet(), backtrackArm = BacktrackArm.LpAggressive) to false,
            SchedulingArm(
                ArmFamily.Backtrack,
                emptySet(),
                backtrackArm = BacktrackArm.SatOptimized,
                permitsSourceProofs = false,
            ) to false,
            SchedulingArm(ArmFamily.Backtrack, emptySet(), backtrackArm = BacktrackArm.SatOptimized) to true,
        )

        for ((index, peerCase) in peers.withIndex()) {
            val (peer, peerRetired) = peerCase
            val scheduler = schedulerFor(
                listOf(SchedulingArm(ArmFamily.Backtrack, emptySet(), backtrackArm = BacktrackArm.LpDefault), peer),
                retired = booleanArrayOf(false, peerRetired),
            )
            repeat(LP_DECLINED_POST_ROOT_SEGMENTS + 3) { turn ->
                val settlement = runTurn(scheduler, stalled, newSearch = turn == 0)
                assertNull(settlement.retirement, "peerCase=$index turn=$turn")
            }
        }
    }

    @Test
    fun `lp arm with a reserved minimum share should never retire`() {
        val stalled = SolveStats(
            run = RunStats(backend = "bnb"),
            lp = LpStats(nodePasses = SumResult(1.0), solves = SumResult(1.0), rootBound = 2.0),
        )
        val scheduler = schedulerFor(
            listOf(
                SchedulingArm(ArmFamily.Backtrack, emptySet(), backtrackArm = BacktrackArm.LpDefault),
                SchedulingArm(ArmFamily.Backtrack, emptySet(), backtrackArm = BacktrackArm.SatOptimized),
            ),
            minShares = doubleArrayOf(LINEAR_MIP_LP_SHARE, 0.0),
        )

        repeat(LP_DECLINED_POST_ROOT_SEGMENTS + 3) { turn ->
            assertNull(runTurn(scheduler, stalled, newSearch = turn == 0).retirement)
        }
    }

    @Test
    fun `lp arm on a model with continuous columns should never retire as unproductive`() {
        val stalled = SolveStats(
            run = RunStats(backend = "bnb"),
            lp = LpStats(nodePasses = SumResult(1.0), solves = SumResult(1.0), rootBound = 2.0),
        )
        val scheduler = schedulerFor(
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
        )

        repeat(LP_DECLINED_POST_ROOT_SEGMENTS + 3) { turn ->
            assertNull(runTurn(scheduler, stalled, newSearch = turn == 0).retirement)
        }
    }

    @Test
    fun `unreserved csp native bnb arm should get post solve turns only after first node solve completes`() {
        val arms = listOf(
            SchedulingArm(ArmFamily.Backtrack, emptySet(), backtrackArm = BacktrackArm.LpDefault),
            SchedulingArm(ArmFamily.Backtrack, emptySet(), backtrackArm = BacktrackArm.SatOptimized),
        )
        val cspProfile = ProblemProfile(ProblemClass.FiniteCp, optimizing = false, wide = false, scheduling = false)
        val scheduler = schedulerFor(arms, profile = cspProfile)
        // Paused multi-slice node solve: lp.solves is already 1 while search.nodes remains 0 until completion.
        val pausedFirstSolve = SolveStats(
            run = RunStats(backend = "bnb"),
            search = SearchStats(nodes = SumResult(0.0)),
            lp = LpStats(
                nodePasses = SumResult(1.0),
                solves = SumResult(1.0),
                nodeRoute = LpRouteSolveStats(pivots = SumResult(500.0)),
            ),
        )
        val completedFirstSolve = SolveStats(
            run = RunStats(backend = "bnb"),
            search = SearchStats(nodes = SumResult(1.0)),
            lp = LpStats(
                nodePasses = SumResult(1.0),
                solves = SumResult(1.0),
                nodeRoute = LpRouteSolveStats(pivots = SumResult(800.0)),
            ),
        )

        repeat(LP_DECLINED_POST_ROOT_SEGMENTS - 1) { turn ->
            assertNull(runTurn(scheduler, pausedFirstSolve, newSearch = turn == 0).retirement)
        }
        // Completing the first node solve resets the unproductive streak and opens the full post-solve window.
        assertNull(runTurn(scheduler, completedFirstSolve, newSearch = false).retirement)
        repeat(LP_DECLINED_POST_ROOT_SEGMENTS - 1) {
            assertNull(runTurn(scheduler, completedFirstSolve, newSearch = false).retirement)
        }
        val retired = runTurn(scheduler, completedFirstSolve, newSearch = false)

        assertEquals(0, retired.retirement?.arm)
    }

    @Test
    fun `reproducible portfolio should deterministically retire unproductive native bnb and keep complete peer`() {
        fun runPortfolio(stepMillis: Long, productive: Boolean): List<Int> {
            val clock = TestTimeSource()
            val slices = IntArray(2)
            val bnbHandle = object : ResumableSearch {
                override val isDone: Boolean get() = false
                override var work: Long = 0L
                    private set
                override val stats: SolveStats
                    get() = SolveStats(
                        run = RunStats(backend = "bnb"),
                        search = SearchStats(nodes = SumResult(slices[0].toDouble())),
                        lp = LpStats(
                            nodePasses = SumResult(slices[0].toDouble()),
                            solves = SumResult(slices[0].toDouble()),
                            pruned = SumResult(if (productive) slices[0].toDouble() else 0.0),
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
                it.minimize(ExecutionControl { slices.sum() >= 20 })
            }
            return slices.toList()
        }

        val fastClock = runPortfolio(stepMillis = 1L, productive = false)
        val slowClock = runPortfolio(stepMillis = 750L, productive = false)
        val productiveControl = runPortfolio(stepMillis = 1L, productive = true)

        assertEquals(fastClock, slowClock)
        assertTrue(fastClock[0] < productiveControl[0])
        assertTrue(fastClock[1] > productiveControl[1])
    }
}
