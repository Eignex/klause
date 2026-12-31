package com.eignex.klause.portfolio

import com.eignex.klause.stats.LpPhaseStats
import com.eignex.klause.stats.LpRouteSolveStats
import com.eignex.klause.stats.LpStats
import com.eignex.klause.stats.ProblemClass
import com.eignex.klause.stats.ProblemProfile
import com.eignex.klause.stats.RunStats
import com.eignex.klause.stats.SearchStats
import com.eignex.klause.stats.SolveStats
import com.eignex.kumulant.stat.summary.SumResult
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNull
import kotlin.time.TestTimeSource

class PortfolioSchedulerVacuousLpRetirementTest {
    private val limits = SliceLimits(1, 10, 10, 100, 1.5)
    private val cpProfile = ProblemProfile(ProblemClass.FiniteCp, optimizing = true, wide = false, scheduling = false)

    private fun schedulerFor(
        minShares: DoubleArray = doubleArrayOf(),
        profile: ProblemProfile? = cpProfile,
    ): PortfolioScheduler {
        val arms = listOf(
            SchedulingArm(
                ArmFamily.Backtrack,
                setOf(Signal.Floor, Signal.CutUses, Signal.BoundUses),
                backtrackArm = BacktrackArm.LpDefault,
            ),
            SchedulingArm(ArmFamily.Backtrack, emptySet(), backtrackArm = BacktrackArm.SatOptimized),
        )
        val snap = Array(arms.size) { ArmSnapshot(preparationPending = false, hasResumableSearch = true) }
        val roster = SchedulingRoster(arms, snap, BooleanArray(arms.size), BooleanArray(arms.size))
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
        creditSignal: Signal? = null,
    ): SegmentSettlement {
        val claim = checkNotNull(scheduler.claim(0) { it == 0 })
        if (creditSignal != null) scheduler.credit(0, creditSignal, 1.0)
        val settlement = scheduler.settle(
            claim,
            stats,
            newSearch = newSearch,
            work = 10L,
            failed = false,
            initializationCancelled = false,
        )
        scheduler.finish(claim, 0L)
        return settlement
    }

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
    fun `vacuous root lp with declined node template preparation should retire on first post root segment`() {
        for (rootBound in listOf(Double.NaN, 0.0, -52.0)) {
            for (templateDeclined in listOf(true, false)) {
                val scheduler = schedulerFor()
                val stats = SolveStats(
                    lp = LpStats(
                        nodePasses = SumResult(4.0),
                        rootBound = rootBound,
                        rootRoute = LpRouteSolveStats(passes = SumResult(1.0), pivots = SumResult(250.0)),
                        phases = if (templateDeclined) templatePhase(declined = 4L) else emptyMap(),
                    ),
                )

                val first = runTurn(scheduler, stats, newSearch = true)

                if (templateDeclined) {
                    assertEquals(0, first.retirement?.arm, "rootBound=$rootBound")
                } else {
                    assertNull(first.retirement, "rootBound=$rootBound")
                }
            }
        }
    }

    @Test
    fun `declined node lp with prepared template root fixes or shared bound credit should wait full window`() {
        val cases = listOf(
            Triple("template-prepared", null, LpStats(
                nodePasses = SumResult(4.0),
                rootBound = -10.0,
                rootRoute = LpRouteSolveStats(passes = SumResult(1.0), pivots = SumResult(200.0)),
                phases = templatePhase(declined = 4L, prepared = 1L),
            )),
            Triple("root-fixes", null, LpStats(
                nodePasses = SumResult(4.0),
                rootBound = 0.0,
                rootReducedCostFixes = SumResult(2.0),
                rootRoute = LpRouteSolveStats(passes = SumResult(1.0), pivots = SumResult(200.0)),
                phases = templatePhase(declined = 4L),
            )),
            Triple("shared-bound-use", Signal.BoundUses, LpStats(
                nodePasses = SumResult(4.0),
                rootBound = 0.0,
                rootRoute = LpRouteSolveStats(passes = SumResult(1.0), pivots = SumResult(200.0)),
                phases = templatePhase(declined = 4L),
            )),
        )
        for ((name, firstCredit, lpStats) in cases) {
            val scheduler = schedulerFor()
            val stats = SolveStats(lp = lpStats)

            repeat(LP_DECLINED_POST_ROOT_SEGMENTS - 1) { turn ->
                val credit = if (turn == 0) firstCredit else null
                assertNull(
                    runTurn(scheduler, stats, newSearch = turn == 0, creditSignal = credit).retirement,
                    "case=$name turn=$turn",
                )
            }
            val finalSettlement = runTurn(scheduler, stats, newSearch = false)

            assertEquals(0, finalSettlement.retirement?.arm, "case=$name")
        }
    }

    @Test
    fun `positive root bound with declined templates should retire at vacuous limit`() {
        val scheduler = schedulerFor()
        val stats = SolveStats(
            lp = LpStats(
                nodePasses = SumResult(4.0),
                rootBound = 10.0,
                rootRoute = LpRouteSolveStats(passes = SumResult(1.0), pivots = SumResult(200.0)),
                phases = templatePhase(declined = 4L),
            ),
        )

        repeat(LP_VACUOUS_UNPRODUCTIVE_SEGMENTS - 1) { turn ->
            assertNull(runTurn(scheduler, stats, newSearch = turn == 0).retirement, "turn=$turn")
        }
        val finalSettlement = runTurn(scheduler, stats, newSearch = false)

        assertEquals(0, finalSettlement.retirement?.arm)
    }

    @Test
    fun `unreserved post root lp with zero root bound or declined templates should retire faster when unproductive`() {
        val cases = listOf(
            Triple("zero-root-bound", true, LpStats(
                nodePasses = SumResult(10.0),
                solves = SumResult(10.0),
                rootBound = 0.0,
                rootRoute = LpRouteSolveStats(passes = SumResult(1.0), pivots = SumResult(100.0)),
                nodeRoute = LpRouteSolveStats(pivots = SumResult(200.0)),
            )),
            Triple("node-template-declined", true, LpStats(
                nodePasses = SumResult(3.0),
                solves = SumResult(2.0),
                rootBound = 1.0,
                rootRoute = LpRouteSolveStats(passes = SumResult(1.0), pivots = SumResult(800.0)),
                nodeRoute = LpRouteSolveStats(pivots = SumResult(100.0)),
                phases = templatePhase(declined = 6L),
            )),
            Triple("positive-root-bound-control", false, LpStats(
                nodePasses = SumResult(10.0),
                solves = SumResult(10.0),
                rootBound = 2.0,
                rootRoute = LpRouteSolveStats(passes = SumResult(1.0), pivots = SumResult(100.0)),
                nodeRoute = LpRouteSolveStats(pivots = SumResult(200.0)),
            )),
        )
        for ((name, fastRetire, lpStats) in cases) {
            val scheduler = schedulerFor()
            val stats = SolveStats(
                run = RunStats(backend = "bnb"),
                search = SearchStats(nodes = SumResult(10.0)),
                lp = lpStats,
            )
            val expectedTurns = if (fastRetire) LP_VACUOUS_UNPRODUCTIVE_SEGMENTS else LP_UNPRODUCTIVE_SEGMENTS

            repeat(expectedTurns - 1) { turn ->
                assertNull(runTurn(scheduler, stats, newSearch = turn == 0).retirement, "case=$name turn=$turn")
            }
            val finalSettlement = runTurn(scheduler, stats, newSearch = false)

            assertEquals(0, finalSettlement.retirement?.arm, "case=$name")
        }
    }

    @Test
    fun `reserved lp arm with vacuous root bound should keep reserved patience and never retire on real columns`() {
        for (realColumns in listOf(false, true)) {
            val profile = if (realColumns) {
                ProblemProfile(ProblemClass.MixedInteger, optimizing = true, wide = false, scheduling = false)
            } else {
                cpProfile
            }
            val scheduler = schedulerFor(minShares = doubleArrayOf(LINEAR_MIP_LP_SHARE, 0.0), profile = profile)
            val stats = SolveStats(
                run = RunStats(backend = "bnb"),
                search = SearchStats(nodes = SumResult(5.0)),
                lp = LpStats(
                    nodePasses = SumResult(5.0),
                    solves = SumResult(5.0),
                    rootBound = 0.0,
                    rootRoute = LpRouteSolveStats(passes = SumResult(1.0), pivots = SumResult(100.0)),
                    phases = templatePhase(declined = 4L),
                ),
            )

            repeat(LP_RESERVED_UNPRODUCTIVE_SEGMENTS - 1) { turn ->
                assertNull(runTurn(scheduler, stats, newSearch = turn == 0).retirement, "real=$realColumns turn=$turn")
            }
            val finalSettlement = runTurn(scheduler, stats, newSearch = false)

            if (realColumns) {
                assertNull(finalSettlement.retirement)
            } else {
                assertEquals(0, finalSettlement.retirement?.arm)
            }
        }
    }
}
