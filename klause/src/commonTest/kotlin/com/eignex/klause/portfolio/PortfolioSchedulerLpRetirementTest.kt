package com.eignex.klause.portfolio

import com.eignex.klause.stats.LpPhaseStats
import com.eignex.klause.stats.LpRouteSolveStats
import com.eignex.klause.stats.LpStats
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
    private val stalledTree = SolveStats(
        search = SearchStats(nodes = SumResult(1.0)),
        lp = LpStats(nodePasses = SumResult(1.0), solves = SumResult(1.0), rootBound = 2.0),
    )

    private fun lpAndSatArms(
        lpSignals: Set<Signal> = emptySet(),
        satSignals: Set<Signal> = emptySet(),
        lpTree: Boolean = false,
    ) = listOf(
        SchedulingArm(
            ArmFamily.Backtrack, lpSignals, backtrackArm = BacktrackArm.LpDefault, lpTreeProvider = { lpTree },
        ),
        SchedulingArm(ArmFamily.Backtrack, satSignals, backtrackArm = BacktrackArm.SatOptimized),
    )

    private fun standbyArm() = SchedulingArm(
        ArmFamily.Backtrack,
        emptySet(),
        backtrackArm = BacktrackArm.ConflictDriven,
        standbyForLp = true,
    )

    private fun templatePhase(declined: Long, prepared: Long = 0L): Map<String, LpPhaseStats> = mapOf(
        "TEMPLATE_PREPARATION_NODE" to LpPhaseStats(
            calls = declined + prepared,
            outcomes = buildMap {
                if (declined > 0L) put("DECLINED", declined)
                if (prepared > 0L) put("PREPARED", prepared)
            },
        ),
    )

    @Test
    fun `unproductive lp arms should retire alongside a complete peer across stalled shapes`() {
        val cases = listOf("tree-static", "zero-pivot", "stalled-prep", "cp-floor-only")
        for (mode in cases) {
            val signals = if (mode == "tree-static" || mode == "cp-floor-only") setOf(Signal.Floor) else emptySet()
            val scheduler = testScheduler(
                lpAndSatArms(signals, signals, lpTree = mode == "tree-static"),
                preparing = mode == "stalled-prep",
                profile = cpOptProfile,
            )
            fun statsAt(turn: Int) = when (mode) {
                "tree-static" -> SolveStats(
                    search = SearchStats(nodes = SumResult((turn + 1).toDouble())),
                    lp = LpStats(
                        nodePasses = SumResult((turn + 1).toDouble()),
                        solves = SumResult((turn + 2).toDouble()),
                        rootBound = 2.0,
                        cuts = SumResult(4.0),
                        nodeRoute = LpRouteSolveStats(pivots = SumResult((turn + 1) * 500.0)),
                    ),
                )

                "zero-pivot" -> SolveStats(
                    lp = LpStats(
                        nodePasses = SumResult((turn + 1) * 15.0),
                        solves = SumResult((turn + 1) * 8.0),
                        rootBound = -51.0,
                        rootRoute = LpRouteSolveStats(passes = SumResult(3.0), pivots = SumResult(1400.0)),
                        nodeRoute = LpRouteSolveStats(pivots = SumResult(0.0)),
                    ),
                )

                "stalled-prep" -> SolveStats(
                    lp = LpStats(rootRoute = LpRouteSolveStats(passes = SumResult(1.0), pivots = SumResult(1500.0))),
                )

                else -> SolveStats(
                    run = RunStats(backend = "backtrack"),
                    lp = LpStats(
                        nodePasses = SumResult((turn + 1).toDouble()),
                        solves = SumResult((turn + 1).toDouble()),
                        rootBound = 2.0,
                        nodeRoute = LpRouteSolveStats(pivots = SumResult((turn + 1) * 200.0)),
                    ),
                )
            }
            val prep = mode == "stalled-prep"
            val work = if (prep) 0L else 10L
            val credit = if (mode == "cp-floor-only") Signal.Floor else null

            repeat(LP_UNPRODUCTIVE_SEGMENTS - 1) { turn ->
                assertNull(
                    scheduler.runTurn(
                        0, statsAt(turn), newSearch = turn == 0, work = work, preparing = prep, creditSignal = credit,
                    ).retirement,
                    "mode=$mode turn=$turn",
                )
            }
            val retired = scheduler.runTurn(
                0,
                statsAt(LP_UNPRODUCTIVE_SEGMENTS - 1),
                newSearch = false,
                work = work,
                preparing = prep,
                creditSignal = credit,
            )

            assertEquals(0, retired.retirement?.arm, "mode=$mode")
        }
    }

    @Test
    fun `lp arm should stay active while producing prunes fixes backjumps bound progress or shared uses`() {
        val signals = setOf(Signal.Floor, Signal.CutUses, Signal.BoundUses)
        val modes = listOf(
            "prune", "tree-infeasible", "fix", "backjump", "root-bound", "tree-floor", "cut-use", "bound-use",
        )
        for (mode in modes) {
            val lpTree = mode == "tree-floor" || mode == "tree-infeasible"
            val scheduler = testScheduler(lpAndSatArms(signals, signals, lpTree), profile = cpOptProfile)
            repeat(LP_UNPRODUCTIVE_SEGMENTS + 3) { turn ->
                val count = (turn + 1).toDouble()
                val stats = SolveStats(
                    search = SearchStats(fails = SumResult(if (mode == "tree-infeasible") count else 0.0)),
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
                    "tree-floor" -> Signal.Floor
                    "cut-use" -> Signal.CutUses
                    "bound-use" -> Signal.BoundUses
                    else -> null
                }
                assertNull(
                    scheduler.runTurn(0, stats, newSearch = turn == 0, work = 10L, creditSignal = signal).retirement,
                    "mode=$mode turn=$turn",
                )
            }
        }
    }

    @Test
    fun `lp arm should stay active when idle peer settlements consume its shared cut or bound credit`() {
        for (signal in listOf(Signal.CutUses, Signal.BoundUses)) {
            val arms = lpAndSatArms(setOf(signal), setOf(signal), lpTree = true)
            val scheduler = testScheduler(arms, profile = cpOptProfile)
            repeat(LP_UNPRODUCTIVE_SEGMENTS + 3) { turn ->
                scheduler.runTurn(1, null, newSearch = turn == 0, work = 10L, creditArm = 0, creditSignal = signal)
                assertNull(
                    scheduler.runTurn(0, stalledTree, newSearch = turn == 0, work = 10L).retirement,
                    "signal=$signal turn=$turn",
                )
            }
        }
    }

    @Test
    fun `lp arm should never retire without a proof capable non lp peer or on continuous columns`() {
        val cases = listOf(
            Triple(SchedulingArm(ArmFamily.LocalSearch, emptySet()), false, cpOptProfile),
            Triple(
                SchedulingArm(ArmFamily.Backtrack, emptySet(), backtrackArm = BacktrackArm.LpAggressive),
                false,
                cpOptProfile,
            ),
            Triple(
                SchedulingArm(
                    ArmFamily.Backtrack,
                    emptySet(),
                    backtrackArm = BacktrackArm.SatOptimized,
                    permitsSourceProofs = false,
                ),
                false,
                cpOptProfile,
            ),
            Triple(
                SchedulingArm(ArmFamily.Backtrack, emptySet(), backtrackArm = BacktrackArm.SatOptimized),
                true,
                cpOptProfile,
            ),
            Triple(
                SchedulingArm(ArmFamily.Backtrack, emptySet(), backtrackArm = BacktrackArm.SatOptimized),
                false,
                mipOptProfile,
            ),
        )
        for ((index, spec) in cases.withIndex()) {
            val (peer, peerRetired, profile) = spec
            val arms = listOf(lpAndSatArms(lpTree = true).first(), peer)
            val scheduler = testScheduler(arms, retired = booleanArrayOf(false, peerRetired), profile = profile)
            repeat(LP_UNPRODUCTIVE_SEGMENTS + 3) { turn ->
                assertNull(
                    scheduler.runTurn(0, stalledTree, newSearch = turn == 0, work = 10L).retirement,
                    "case=$index turn=$turn",
                )
            }
        }
    }

    @Test
    fun `reserved lp arm without real columns should retire after sustained zero reward and reset on reward`() {
        for (rewarded in listOf(false, true)) {
            val scheduler = testScheduler(
                lpAndSatArms(lpSignals = setOf(Signal.ClauseUses), lpTree = true),
                minShares = doubleArrayOf(LINEAR_MIP_LP_SHARE, 0.0),
                profile = cpOptProfile,
            )
            val sig = if (rewarded) Signal.ClauseUses else null
            repeat(LP_RESERVED_UNPRODUCTIVE_SEGMENTS - 1) { turn ->
                assertNull(
                    scheduler.runTurn(0, stalledTree, newSearch = turn == 0, work = 10L, creditSignal = sig).retirement,
                )
            }
            val last = scheduler.runTurn(0, stalledTree, newSearch = false, work = 10L, creditSignal = sig)
            if (rewarded) assertNull(last.retirement) else assertEquals(0, last.retirement?.arm)
        }

        val reset = testScheduler(
            lpAndSatArms(lpSignals = setOf(Signal.ClauseUses), lpTree = true),
            minShares = doubleArrayOf(LINEAR_MIP_LP_SHARE, 0.0),
            profile = cpOptProfile,
        )
        repeat(LP_RESERVED_UNPRODUCTIVE_SEGMENTS - 1) { turn ->
            assertNull(reset.runTurn(0, stalledTree, newSearch = turn == 0, work = 10L).retirement)
        }
        assertNull(reset.runTurn(0, stalledTree, work = 10L, creditSignal = Signal.ClauseUses).retirement)
        repeat(LP_RESERVED_UNPRODUCTIVE_SEGMENTS - 1) {
            assertNull(reset.runTurn(0, stalledTree, work = 10L).retirement)
        }
        assertEquals(0, reset.runTurn(0, stalledTree, work = 10L).retirement?.arm)
    }

    @Test
    fun `unreserved csp lp tree arm should get post solve turns only after first node solve completes`() {
        val scheduler = testScheduler(lpAndSatArms(lpTree = true), profile = cpSatProfile)
        fun nodeStats(nodes: Double, pivots: Double) = SolveStats(
            search = SearchStats(nodes = SumResult(nodes)),
            lp = LpStats(
                nodePasses = SumResult(1.0),
                solves = SumResult(1.0),
                nodeRoute = LpRouteSolveStats(pivots = SumResult(pivots)),
            ),
        )
        val paused = nodeStats(0.0, 500.0)
        val completed = nodeStats(1.0, 800.0)

        repeat(LP_UNPRODUCTIVE_SEGMENTS - 1) { turn ->
            assertNull(scheduler.runTurn(0, paused, newSearch = turn == 0, work = 10L).retirement)
        }
        repeat(LP_UNPRODUCTIVE_SEGMENTS) {
            assertNull(scheduler.runTurn(0, completed, work = 10L).retirement)
        }
        assertEquals(0, scheduler.runTurn(0, completed, work = 10L).retirement?.arm)
    }

    @Test
    fun `reproducible portfolio should deterministically retire unproductive lp tree and keep complete peer`() {
        fun runPortfolio(stepMillis: Long, productive: Boolean): List<Int> {
            val clock = TestTimeSource()
            val slices = IntArray(2)
            val tree = statsSearch(onSlice = {
                slices[0]++
                clock += stepMillis.milliseconds
            }) {
                SolveStats(
                    search = SearchStats(nodes = SumResult(slices[0].toDouble())),
                    lp = LpStats(
                        nodePasses = SumResult(slices[0].toDouble()),
                        solves = SumResult(slices[0].toDouble()),
                        pruned = SumResult(if (productive) slices[0].toDouble() else 0.0),
                        rootBound = 2.0,
                        nodeRoute = LpRouteSolveStats(pivots = SumResult(slices[0] * 100.0)),
                    ),
                )
            }
            val cp = statsSearch(onSlice = {
                slices[1]++
                clock += 2.milliseconds
            })
            val workers = listOf(
                trackingWorker("bt/lp-default", 0, tree).also {
                    it.backtrackArm = BacktrackArm.LpDefault
                    it.lpTree = true
                },
                trackingWorker("bt/satOptimized", 1, cp).also { it.backtrackArm = BacktrackArm.SatOptimized },
            )
            Portfolio.thompson(
                workers, seed = 7L, baseSliceWork = 10L, maxSliceWork = 10L, sliceGrowth = 1.0, profile = cpOptProfile,
            ).also {
                it.reproducible = true
                it.runTimeSource = clock
            }.use { it.minimize(ExecutionControl { slices.sum() >= 20 }) }
            return slices.toList()
        }

        val fastClock = runPortfolio(stepMillis = 1L, productive = false)
        val slowClock = runPortfolio(stepMillis = 750L, productive = false)
        val productiveControl = runPortfolio(stepMillis = 1L, productive = true)

        assertEquals(fastClock, slowClock)
        assertTrue(fastClock[0] < productiveControl[0])
        assertTrue(fastClock[1] > productiveControl[1])
    }

    @Test
    fun `retiring an unproductive lp arm should promote standby only to backfill an underfilled multi core lane`() {
        for (lanes in listOf(1, 2)) {
            val retired = BooleanArray(3)
            val arms = lpAndSatArms(lpTree = true) + standbyArm()
            val scheduler = testScheduler(arms, lanes = lanes, retired = retired, profile = cpOptProfile)
            assertNull(scheduler.claim(0) { it == 2 })

            repeat(LP_UNPRODUCTIVE_SEGMENTS - 1) { turn ->
                assertNull(scheduler.runTurn(0, stalledTree, newSearch = turn == 0, work = 10L).retirement)
            }
            assertEquals(0, scheduler.runTurn(0, stalledTree, work = 10L).retirement?.arm)
            retired[0] = true

            val promoted = scheduler.claim(0) { it == 2 }
            if (lanes == 1) assertNull(promoted) else assertEquals(2, promoted?.arm)
        }
    }

    @Test
    fun `standby skipped after lp retirement should promote when a surviving primary later retires`() {
        val retired = BooleanArray(4)
        val arms = lpAndSatArms(lpTree = true) +
            listOf(SchedulingArm(ArmFamily.LocalSearch, COUNTED_SIGNALS), standbyArm())
        val scheduler = testScheduler(arms, lanes = 2, retired = retired, profile = cpOptProfile)
        repeat(LP_UNPRODUCTIVE_SEGMENTS) { turn ->
            scheduler.runTurn(0, stalledTree, newSearch = turn == 0, work = 10L)
        }
        retired[0] = true
        assertNull(scheduler.claim(0) { it == 3 })

        scheduler.endFeasibilityCoverage()
        scheduler.incumbentImproved(1)
        scheduler.startImprovementPhase()
        repeat(DEDICATED_INCOMPLETE_RETIRE_SEGMENTS) { turn ->
            scheduler.runTurn(2, null, newSearch = turn == 0, work = 10L)
        }
        retired[2] = true

        assertEquals(3, scheduler.claim(0) { it == 3 }?.arm)
    }

    @Test
    fun `promoted standby arm spinning zero work segments should retire unless repaying work debt`() {
        for (repaying in listOf(false, true)) {
            val retired = BooleanArray(3)
            val arms = lpAndSatArms(lpTree = true) + standbyArm()
            val scheduler = testScheduler(arms, lanes = 2, retired = retired, profile = cpOptProfile)
            repeat(LP_UNPRODUCTIVE_SEGMENTS) { turn ->
                scheduler.runTurn(0, stalledTree, newSearch = turn == 0, work = 10L)
            }
            retired[0] = true

            var lastExit: ArmRetirement? = null
            repeat(STANDBY_ZERO_WORK_RETIRE_SEGMENTS) { turn ->
                lastExit = scheduler.runTurn(
                    2, null, newSearch = turn == 0, work = 0L,
                    beforeSettle = { if (repaying) it.repaidWork = 10L },
                ).retirement
            }
            if (repaying) assertNull(lastExit) else assertEquals(2, lastExit?.arm)
        }
    }

    @Test
    fun `cp lp arm improving incumbents without lp evidence should retire while lp evidence preserves it`() {
        for (reserved in listOf(false, true)) {
            for (hadLpEvidence in listOf(false, true)) {
                val shares = if (reserved) doubleArrayOf(LINEAR_MIP_LP_SHARE, 0.0) else doubleArrayOf()
                val scheduler = testScheduler(
                    lpAndSatArms(setOf(Signal.Improvement, Signal.Glue), setOf(Signal.Improvement)),
                    minShares = shares,
                    profile = cpOptProfile,
                )
                var retiredArm: Int? = null
                repeat(LP_UNPRODUCTIVE_SEGMENTS) { turn ->
                    val stats = SolveStats(
                        run = RunStats(backend = "backtrack"),
                        lp = LpStats(
                            nodePasses = SumResult((turn + 1).toDouble()),
                            solves = SumResult((turn + 1) * 10.0),
                            pruned = SumResult(if (hadLpEvidence) 1.0 else 0.0),
                            rootBound = 0.0,
                            nodeRoute = LpRouteSolveStats(pivots = SumResult((turn + 1) * 100.0)),
                        ),
                    )
                    val settlement = scheduler.runTurn(
                        0, stats, newSearch = turn == 0, work = 10L, creditSignal = Signal.Improvement,
                        beforeSettle = {
                            it.improved = true
                            it.acceptedIncumbents = 1L
                        },
                    )
                    if (settlement.retirement != null) retiredArm = settlement.retirement.arm
                }
                if (hadLpEvidence) {
                    assertNull(retiredArm, "reserved=$reserved")
                } else {
                    assertEquals(0, retiredArm, "reserved=$reserved")
                }
            }
        }
    }

    @Test
    fun `dedicated multi core portfolio should retire unproductive lp lane`() {
        val lpScheduler = testScheduler(
            lpAndSatArms(lpTree = true) + SchedulingArm(ArmFamily.LocalSearch, COUNTED_SIGNALS),
            lanes = 3,
            profile = cpOptProfile,
        )
        val firstClaim = checkNotNull(lpScheduler.claim(0))
        assertEquals(0, firstClaim.arm)
        assertTrue(!firstClaim.whole)
        assertNull(
            lpScheduler.settle(SegmentOutcome(firstClaim, true, firstClaim.sliceWork, null), stalledTree).retirement,
        )
        lpScheduler.finish(firstClaim, 0L)
        repeat(LP_UNPRODUCTIVE_SEGMENTS - 2) { assertNull(lpScheduler.runTurn(0, stalledTree, work = 10L).retirement) }
        assertEquals(0, lpScheduler.runTurn(0, stalledTree, work = 10L).retirement?.arm)
    }

    @Test
    fun `dedicated multi core portfolio should retire stalled incomplete lane`() {
        val lsScheduler = testScheduler(
            listOf(
                SchedulingArm(ArmFamily.Backtrack, emptySet(), backtrackArm = BacktrackArm.SatOptimized),
                SchedulingArm(ArmFamily.LocalSearch, COUNTED_SIGNALS),
            ),
            lanes = 2,
            pickArm = 1,
            profile = cpOptProfile,
        )
        lsScheduler.endFeasibilityCoverage()
        lsScheduler.incumbentImproved(0)
        lsScheduler.startImprovementPhase()
        repeat(DEDICATED_INCOMPLETE_RETIRE_SEGMENTS - 1) { turn ->
            assertNull(lsScheduler.runTurn(1, null, newSearch = turn == 0, work = 10L).retirement)
        }
        assertEquals(1, lsScheduler.runTurn(1, null, work = 10L).retirement?.arm)
    }

    @Test
    fun `vacuous root lp with declined node template preparation should retire on first post root segment`() {
        val signals = setOf(Signal.Floor, Signal.CutUses, Signal.BoundUses)
        for (rootBound in listOf(Double.NaN, 0.0, -52.0)) {
            for (declined in listOf(true, false)) {
                val scheduler = testScheduler(lpAndSatArms(signals), profile = cpOptProfile)
                val stats = SolveStats(
                    lp = LpStats(
                        nodePasses = SumResult(4.0),
                        rootBound = rootBound,
                        rootRoute = LpRouteSolveStats(passes = SumResult(1.0), pivots = SumResult(250.0)),
                        phases = if (declined) templatePhase(declined = 4L) else emptyMap(),
                    ),
                )
                val first = scheduler.runTurn(0, stats, newSearch = true, work = 10L)
                if (declined) {
                    assertEquals(0, first.retirement?.arm, "rootBound=$rootBound")
                } else {
                    assertNull(first.retirement, "rootBound=$rootBound")
                }
            }
        }
    }

    @Test
    fun `declined node lp with prepared template root fixes or shared bound credit should wait full window`() {
        val signals = setOf(Signal.Floor, Signal.CutUses, Signal.BoundUses)
        val rootRoute = LpRouteSolveStats(passes = SumResult(1.0), pivots = SumResult(200.0))
        val cases = listOf(
            Triple(
                "template-prepared",
                null,
                LpStats(
                    nodePasses = SumResult(4.0),
                    rootBound = -10.0,
                    rootRoute = rootRoute,
                    phases = templatePhase(4L, 1L),
                ),
            ),
            Triple(
                "root-fixes",
                null,
                LpStats(
                    nodePasses = SumResult(4.0), rootBound = 0.0, rootReducedCostFixes = SumResult(2.0),
                    rootRoute = rootRoute, phases = templatePhase(4L),
                ),
            ),
            Triple(
                "shared-bound-use",
                Signal.BoundUses,
                LpStats(
                    nodePasses = SumResult(4.0),
                    rootBound = 0.0,
                    rootRoute = rootRoute,
                    phases = templatePhase(4L),
                ),
            ),
        )
        for ((name, firstCredit, lpStats) in cases) {
            val scheduler = testScheduler(lpAndSatArms(signals), profile = cpOptProfile)
            val stats = SolveStats(lp = lpStats)
            repeat(LP_DECLINED_POST_ROOT_SEGMENTS - 1) { turn ->
                assertNull(
                    scheduler.runTurn(
                        0, stats, newSearch = turn == 0, work = 10L, creditSignal = if (turn ==
                            0) firstCredit else null,
                    ).retirement,
                    "case=$name turn=$turn",
                )
            }
            assertEquals(0, scheduler.runTurn(0, stats, work = 10L).retirement?.arm, "case=$name")
        }
    }

    @Test
    fun `unreserved post root lp with zero root bound or declined templates should retire faster when unproductive`() {
        val signals = setOf(Signal.Floor, Signal.CutUses, Signal.BoundUses)
        val cases = listOf(
            Triple(
                "zero-root-bound",
                true,
                LpStats(
                    nodePasses = SumResult(10.0), solves = SumResult(10.0), rootBound = 0.0,
                    rootRoute = LpRouteSolveStats(passes = SumResult(1.0), pivots = SumResult(100.0)),
                    nodeRoute = LpRouteSolveStats(pivots = SumResult(200.0)),
                ),
            ),
            Triple(
                "node-template-declined",
                true,
                LpStats(
                    nodePasses = SumResult(3.0), solves = SumResult(2.0), rootBound = 10.0,
                    rootRoute = LpRouteSolveStats(passes = SumResult(1.0), pivots = SumResult(800.0)),
                    nodeRoute = LpRouteSolveStats(pivots = SumResult(100.0)),
                    phases = templatePhase(6L),
                ),
            ),
            Triple(
                "positive-root-bound-control",
                false,
                LpStats(
                    nodePasses = SumResult(10.0), solves = SumResult(10.0), rootBound = 2.0,
                    rootRoute = LpRouteSolveStats(passes = SumResult(1.0), pivots = SumResult(100.0)),
                    nodeRoute = LpRouteSolveStats(pivots = SumResult(200.0)),
                ),
            ),
        )
        for ((name, fastRetire, lpStats) in cases) {
            val scheduler = testScheduler(lpAndSatArms(signals, lpTree = true), profile = cpOptProfile)
            val stats = SolveStats(search = SearchStats(nodes = SumResult(10.0)), lp = lpStats)
            val expectedTurns = if (fastRetire) LP_VACUOUS_UNPRODUCTIVE_SEGMENTS else LP_UNPRODUCTIVE_SEGMENTS
            repeat(expectedTurns - 1) { turn ->
                val settlement = scheduler.runTurn(0, stats, newSearch = turn == 0, work = 10L)
                assertNull(settlement.retirement, "case=$name turn=$turn")
            }
            assertEquals(0, scheduler.runTurn(0, stats, work = 10L).retirement?.arm, "case=$name")
        }
    }

    @Test
    fun `reserved lp arm with vacuous root bound should keep reserved patience and never retire on real columns`() {
        val signals = setOf(Signal.Floor, Signal.CutUses, Signal.BoundUses)
        for (realColumns in listOf(false, true)) {
            val scheduler = testScheduler(
                lpAndSatArms(signals, lpTree = true),
                minShares = doubleArrayOf(LINEAR_MIP_LP_SHARE, 0.0),
                profile = if (realColumns) mipOptProfile else cpOptProfile,
            )
            val stats = SolveStats(
                search = SearchStats(nodes = SumResult(5.0)),
                lp = LpStats(
                    nodePasses = SumResult(5.0), solves = SumResult(5.0), rootBound = 0.0,
                    rootRoute = LpRouteSolveStats(passes = SumResult(1.0), pivots = SumResult(100.0)),
                    phases = templatePhase(4L),
                ),
            )
            repeat(LP_RESERVED_UNPRODUCTIVE_SEGMENTS - 1) { turn ->
                val settlement = scheduler.runTurn(0, stats, newSearch = turn == 0, work = 10L)
                assertNull(settlement.retirement, "real=$realColumns")
            }
            val finalSettlement = scheduler.runTurn(0, stats, work = 10L)
            if (realColumns) {
                assertNull(finalSettlement.retirement)
            } else {
                assertEquals(0, finalSettlement.retirement?.arm)
            }
        }
    }
}
