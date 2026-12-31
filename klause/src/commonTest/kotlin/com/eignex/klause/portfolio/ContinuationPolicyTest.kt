package com.eignex.klause.portfolio

import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.solution.Sample
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertTrue
import kotlin.time.Duration.Companion.milliseconds
import kotlin.time.TestTimeSource

class ContinuationPolicyTest {
    private val sample = Sample(BooleanArray(0), LongArray(0))

    @Test
    fun `improving complete probes should resume immediately with a full slice before waking cold arms`() {
        for (mode in listOf("first-solution", "first-and-improve", "non-restarting-improve")) {
            val sequence = ArrayList<Int>()
            val offeredWork = ArrayList<Long>()
            var probeSlices = 0
            val expectedObj = when (mode) {
                "first-solution" -> 49.0
                "first-and-improve" -> 88.0
                else -> 89.0
            }
            val finder = ObservedSearch(
                ScriptedSearch(
                    offers = { it == 0 },
                    start = if (mode == "first-solution") 50.0 else 90.0,
                    perSlice = if (mode == "first-and-improve") 2 else 1,
                ) {
                    sequence += 1
                    probeSlices++
                },
                onOffer = { _, nodes -> offeredWork += nodes },
                verdict = { if (probeSlices == 2) MinimizeResult.Optimal(sample, expectedObj) else null },
            )
            var coldVisits = 0
            val workers = listOf(
                trackingWorker(
                    "seat0", 0,
                    ScriptedSearch({ mode == "non-restarting-improve" && it == 0 }, 100.0) { sequence += 0 },
                ).also { it.restartingSearch = true },
                trackingWorker("probe", 1, finder).also { it.restartingSearch = mode != "non-restarting-improve" },
                trackingWorker("cold", 2, ScriptedSearch({ false }) {
                    sequence += 2
                    coldVisits++
                }).also {
                    if (mode == "first-solution") {
                        it.family = ArmFamily.Lns
                        it.startAfterIncumbent = true
                    } else {
                        it.restartingSearch = true
                    }
                },
            )
            val result = Portfolio(
                workers, fixedBandit(3, 0),
                baseSliceWork = if (mode == "first-solution") 5_000L else 100L,
                maxSliceWork = if (mode == "first-solution") 150_000L else 1_000L,
                reseedStaleThreshold = 0,
            ).apply {
                reproducible = true
                runTimeSource = TestTimeSource()
            }.use { it.minimize(ExecutionControl { sequence.size >= 10 }) }

            assertEquals(expectedObj, assertIs<MinimizeResult.Optimal>(result).objectiveValue, mode)
            assertEquals(listOf(0, 0, 1, 1), sequence, mode)
            assertEquals(0, coldVisits, mode)
            if (mode != "first-solution") {
                assertTrue(offeredWork.size == 2 && offeredWork[1] > offeredWork[0], "$mode $offeredWork")
            }
        }
    }

    @Test
    fun `a newer improvement from a peer should cancel a queued improving probe continuation`() {
        for (superseded in listOf(false, true)) {
            val clock = TestTimeSource()
            val sequence = ArrayList<Int>()
            val workers = listOf(
                trackingWorker("proof", 0, ScriptedSearch({ superseded && it == 2 }, 80.0) {
                    sequence += 0
                    clock += 10.milliseconds
                }),
                trackingWorker("finder", 1, ScriptedSearch({ it == 0 }, 100.0) {
                    sequence += 1
                    clock += 10.milliseconds
                }).also { it.restartingSearch = true },
                trackingWorker("peer", 2, ScriptedSearch({ false }) {
                    sequence += 2
                    clock += 10.milliseconds
                }).also { it.restartingSearch = true },
            )
            Portfolio(workers, fixedBandit(3, 2), reseedStaleThreshold = 0).apply {
                reproducible = true
                runTimeSource = clock
            }.use { it.minimize(ExecutionControl { sequence.size >= 6 }) }

            assertEquals(listOf(0, 0, 1, 0, 2, if (superseded) 2 else 1), sequence)
        }
    }

    @Test
    fun `local search probe establishing first solution should not schedule continuation`() {
        val sequence = ArrayList<Int>()
        val lsWorkers = listOf(
            trackingWorker("seat0", 0, ScriptedSearch({ false }) { sequence += 0 }).also { it.restartingSearch = true },
            trackingWorker("ls", 1, ScriptedSearch({ it == 0 }, 100.0) { sequence += 1 })
                .also { it.family = ArmFamily.LocalSearch },
            trackingWorker("cold", 2, ScriptedSearch({ false }) { sequence += 2 }).also { it.restartingSearch = true },
        )
        Portfolio(lsWorkers, fixedBandit(3, 0), reseedStaleThreshold = 0).apply {
            reproducible = true
            runTimeSource = TestTimeSource()
        }.use { it.minimize(ExecutionControl { sequence.size >= 4 }) }
        assertEquals(listOf(0, 0, 1, 0), sequence)
    }

    @Test
    fun `faulted probe establishing first solution should not schedule continuation`() {
        for (faulted in listOf(false, true)) {
            val arms = List(2) { SchedulingArm(ArmFamily.Backtrack, emptySet(), restartingSearch = true) }
            val scheduler = testScheduler(arms)
            repeat(2) { turn -> scheduler.runTurn(newSearch = turn == 0) }
            val probe = checkNotNull(scheduler.claim(0))
            assertEquals(1, probe.arm)
            probe.foundFirst = true
            probe.improved = true
            if (faulted) probe.fault = "refuted"
            scheduler.endFeasibilityCoverage()
            scheduler.incumbentImproved(1)
            scheduler.startImprovementPhase()
            scheduler.settle(SegmentOutcome(probe, true, probe.sliceWork, null), null)
            scheduler.finish(probe, 0L)
            assertEquals(if (faulted) 0 else 1, checkNotNull(scheduler.claim(0)).arm)
        }
    }
}
