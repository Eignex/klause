package com.eignex.klause.portfolio

import com.eignex.klause.engine.ResumableSearch
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.stats.LocalSearchStats
import com.eignex.klause.stats.ProblemClass
import com.eignex.klause.stats.ProblemProfile
import com.eignex.klause.stats.SolveStats
import com.eignex.klause.util.ExecutionControl
import com.eignex.kumulant.stat.summary.SumResult
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertTrue
import kotlin.time.Duration.Companion.milliseconds
import kotlin.time.TestTimeSource

class CoveragePolicyPreIncumbentTaperingTest {
    private val limits = SliceLimits(1, 10, 10, 100, 1.5)

    @Test
    fun `multiple stalled pre incumbent local search arms should taper during unsat feasibility proofs`() {
        val clock = TestTimeSource()
        val elapsed = LongArray(3)
        val slices = IntArray(3)
        fun stalledLs(arm: Int, initialViolation: Double, plateauViolation: Double): ResumableSearch {
            val base = ScriptedSearch({ false }) {
                slices[arm]++
                elapsed[arm] += 100L
                clock += 100.milliseconds
            }
            return object : ResumableSearch by base {
                override val stats: SolveStats
                    get() = SolveStats(
                        ls = LocalSearchStats(
                            moves = SumResult(slices[arm] * 10.0),
                            incumbentViolation = if (slices[arm] <= 1) initialViolation else plateauViolation,
                        ),
                    )
            }
        }
        val ls1 = stalledLs(arm = 1, initialViolation = 1_000.0, plateauViolation = 500.0)
        val ls2 = stalledLs(arm = 2, initialViolation = 600.0, plateauViolation = 600.0)
        val workers = listOf(
            trackingWorker("bt", 0, ScriptedSearch({ false }) {
                slices[0]++
                elapsed[0] += 100L
                clock += 100.milliseconds
            }).also { it.restartingSearch = true },
            PortfolioWorker.ofMinimize("ls/cbls", 1, countsInstructions = true, resumable = { ls1 }) { _, _, _, _ ->
                error("the retained handle must resume")
            },
            PortfolioWorker.ofMinimize(
                "ls/ils-basin",
                2,
                countsInstructions = true,
                resumable = { ls2 },
            ) { _, _, _, _ ->
                error("the retained handle must resume")
            },
        )
        val profile = ProblemProfile(ProblemClass.FiniteCp, optimizing = false, wide = false, scheduling = false)

        val result = Portfolio(workers, fixedBandit(3, 1), reseedStaleThreshold = 0, profile = profile).also {
            it.runTimeSource = clock
        }.use { it.minimize(ExecutionControl { elapsed.sum() >= 20_000L }) }

        assertIs<MinimizeResult.Unknown>(result)
        val incomplete = elapsed[1] + elapsed[2]
        assertTrue(elapsed[0] > 5 * incomplete, "complete=${elapsed[0]} ls1=${elapsed[1]} ls2=${elapsed[2]}")
        assertTrue(elapsed[1] > 0L && elapsed[2] > 0L, "ls1=${elapsed[1]} ls2=${elapsed[2]}")
    }

    @Test
    fun `stalled pre incumbent walk should yield while a catching up peer stays untapered until it stalls`() {
        for (peerImproves in listOf(true, false)) {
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
                val bt = checkNotNull(scheduler.claim(0) { it == 0 })
                scheduler.settle(bt, null, newSearch = turn == 0, work = bt.sliceWork, failed = false,
                    initializationCancelled = false)
                scheduler.finish(bt, 0L)
            }
            val leaderStats = SolveStats(ls = LocalSearchStats(moves = SumResult(10.0), incumbentViolation = 10.0))
            repeat(INCOMPLETE_TAPER_STALE_SEGMENTS) { turn ->
                val leader = checkNotNull(scheduler.claim(0) { it == 1 })
                scheduler.settle(leader, leaderStats, newSearch = turn == 0, work = leader.sliceWork, failed = false,
                    initializationCancelled = false)
                scheduler.finish(leader, 0L)
            }
            val openingPeer = checkNotNull(scheduler.claim(0) { it == 2 })
            scheduler.settle(
                openingPeer,
                SolveStats(ls = LocalSearchStats(moves = SumResult(10.0), incumbentViolation = 100.0)),
                newSearch = true,
                work = openingPeer.sliceWork,
                failed = false,
                initializationCancelled = false,
            )
            scheduler.paused(openingPeer, openingConsumedSlice = true, noMoves = false)
            scheduler.finish(openingPeer, 0L)
            scheduler.endFeasibilityCoverage()

            val followUp = checkNotNull(scheduler.claim(0))
            assertEquals(2, followUp.arm, "newly baselined peer should receive follow-up turn")
            val followUpViolation = if (peerImproves) 50.0 else 100.0
            scheduler.settle(
                followUp,
                SolveStats(ls = LocalSearchStats(moves = SumResult(20.0), incumbentViolation = followUpViolation)),
                newSearch = false,
                work = followUp.sliceWork,
                failed = false,
                initializationCancelled = false,
            )
            scheduler.paused(followUp, openingConsumedSlice = true, noMoves = false)
            scheduler.finish(followUp, 0L)

            val afterFollowUp = checkNotNull(scheduler.claim(0))
            val expectedArm = if (peerImproves) 2 else 0
            assertEquals(expectedArm, afterFollowUp.arm, "peerImproves=$peerImproves")
        }
    }
}
