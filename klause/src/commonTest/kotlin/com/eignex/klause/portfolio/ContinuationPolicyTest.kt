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
    @Test
    fun `a complete probe establishing the first solution should resume before waking cold arms`() {
        val sample = Sample(BooleanArray(0), LongArray(0))
        val sequence = ArrayList<Int>()
        var coldVisits = 0
        var finderSlices = 0
        val finder = ObservedSearch(
            ScriptedSearch({ it == 0 }, start = 50.0) {
                sequence += 1
                finderSlices++
            },
            verdict = { if (finderSlices == 2) MinimizeResult.Optimal(sample, 49.0) else null },
        )
        val workers = listOf(
            trackingWorker("seat0", 0, ScriptedSearch({ false }) { sequence += 0 })
                .also { it.restartingSearch = true },
            trackingWorker("domwdeg", 1, finder)
                .also { it.restartingSearch = true },
            trackingWorker("alns", 2, ScriptedSearch({ false }) {
                sequence += 2
                coldVisits++
            }).also {
                it.family = ArmFamily.Lns
                it.startAfterIncumbent = true
            },
        )

        val result = Portfolio(workers, fixedBandit(3, 0), reseedStaleThreshold = 0).apply {
            reproducible = true
            runTimeSource = TestTimeSource()
        }.use { it.minimize(ExecutionControl { sequence.size >= 10 }) }

        assertEquals(49.0, assertIs<MinimizeResult.Optimal>(result).objectiveValue)
        assertEquals(listOf(0, 0, 1, 1), sequence)
        assertEquals(0, coldVisits)
    }

    @Test
    fun `a stalling initial probe that found the first solution should hand off after one continuation slice`() {
        val sequence = ArrayList<Int>()
        val workers = listOf(
            trackingWorker("seat0", 0, ScriptedSearch({ false }) { sequence += 0 })
                .also { it.restartingSearch = true },
            trackingWorker("finder", 1, ScriptedSearch({ it == 0 }, start = 50.0) { sequence += 1 })
                .also { it.restartingSearch = true },
            trackingWorker("cold", 2, ScriptedSearch({ false }) { sequence += 2 })
                .also { it.restartingSearch = true },
        )

        Portfolio(workers, fixedBandit(3, 0), reseedStaleThreshold = 0).apply {
            reproducible = true
            runTimeSource = TestTimeSource()
        }.use { it.minimize(ExecutionControl { sequence.size >= 6 }) }

        assertEquals(listOf(0, 0, 1, 1, 2, 0), sequence)
    }

    @Test
    fun `a probe establishing and improving the first solution should get a full resumption slice`() {
        val sample = Sample(BooleanArray(0), LongArray(0))
        val sequence = ArrayList<Int>()
        val offeredWork = ArrayList<Long>()
        var finderSlices = 0
        val finder = ObservedSearch(
            ScriptedSearch({ it == 0 }, start = 90.0, perSlice = 2) {
                sequence += 1
                finderSlices++
            },
            onOffer = { _, nodes -> offeredWork += nodes },
            verdict = { if (finderSlices == 2) MinimizeResult.Optimal(sample, 88.0) else null },
        )
        val workers = listOf(
            trackingWorker("seat0", 0, ScriptedSearch({ false }) { sequence += 0 })
                .also { it.restartingSearch = true },
            trackingWorker("finder", 1, finder)
                .also { it.restartingSearch = true },
            trackingWorker("cold", 2, ScriptedSearch({ false }) { sequence += 2 })
                .also { it.restartingSearch = true },
        )

        val result = Portfolio(
            workers,
            fixedBandit(3, 0),
            baseSliceWork = 100L,
            maxSliceWork = 1_000L,
            reseedStaleThreshold = 0,
        ).apply {
            reproducible = true
            runTimeSource = TestTimeSource()
        }.use { it.minimize(ExecutionControl { sequence.size >= 10 }) }

        assertEquals(88.0, assertIs<MinimizeResult.Optimal>(result).objectiveValue)
        assertEquals(listOf(0, 0, 1, 1), sequence)
        assertEquals(2, offeredWork.size)
        assertTrue(offeredWork[1] > offeredWork[0], "expected full resumption slice, got $offeredWork")
    }

    @Test
    fun `a non restarting probe improving an existing incumbent should get a full resumption slice`() {
        val sample = Sample(BooleanArray(0), LongArray(0))
        val sequence = ArrayList<Int>()
        val offeredWork = ArrayList<Long>()
        var improverSlices = 0
        val improver = ObservedSearch(
            ScriptedSearch({ it == 0 }, start = 90.0) {
                sequence += 1
                improverSlices++
            },
            onOffer = { _, nodes -> offeredWork += nodes },
            verdict = { if (improverSlices == 2) MinimizeResult.Optimal(sample, 89.0) else null },
        )
        val workers = listOf(
            trackingWorker("seat0", 0, ScriptedSearch({ it == 0 }, start = 100.0) { sequence += 0 })
                .also { it.restartingSearch = true },
            trackingWorker("retained", 1, improver),
            trackingWorker("cold", 2, ScriptedSearch({ false }) { sequence += 2 })
                .also { it.restartingSearch = true },
        )

        val result = Portfolio(
            workers,
            fixedBandit(3, 0),
            baseSliceWork = 100L,
            maxSliceWork = 1_000L,
            reseedStaleThreshold = 0,
        ).apply {
            reproducible = true
            runTimeSource = TestTimeSource()
        }.use { it.minimize(ExecutionControl { sequence.size >= 10 }) }

        assertEquals(89.0, assertIs<MinimizeResult.Optimal>(result).objectiveValue)
        assertEquals(listOf(0, 0, 1, 1), sequence)
        assertEquals(2, offeredWork.size)
        assertTrue(offeredWork[1] > offeredWork[0], "expected full resumption slice, got $offeredWork")
    }

    @Test
    fun `a newer improvement from a peer should cancel a queued improving probe continuation`() {
        for (superseded in listOf(false, true)) {
            val clock = TestTimeSource()
            val sequence = ArrayList<Int>()
            val workers = listOf(
                trackingWorker("proof", 0, ScriptedSearch({ superseded && it == 2 }, start = 80.0) {
                    sequence += 0
                    clock += 10.milliseconds
                }),
                trackingWorker("finder", 1, ScriptedSearch({ it == 0 }, start = 100.0) {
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
    fun `seat zero finding the first solution should stay in fast start without a stale later continuation`() {
        val sequence = ArrayList<Int>()
        val workers = listOf(
            trackingWorker("seat0", 0, ScriptedSearch({ it == 0 }, start = 100.0) { sequence += 0 })
                .also { it.restartingSearch = true },
            trackingWorker("peer", 1, ScriptedSearch({ false }) { sequence += 1 })
                .also { it.restartingSearch = true },
        )

        Portfolio(workers, fixedBandit(2, 1), reseedStaleThreshold = 0).apply {
            reproducible = true
            runTimeSource = TestTimeSource()
        }.use { it.minimize(ExecutionControl { sequence.size >= 4 }) }

        assertEquals(listOf(0, 0, 1, 1), sequence)
    }

    @Test
    fun `a local search probe establishing the first solution should not trigger improving probe continuation`() {
        val sequence = ArrayList<Int>()
        val workers = listOf(
            trackingWorker("seat0", 0, ScriptedSearch({ false }) { sequence += 0 })
                .also { it.restartingSearch = true },
            trackingWorker("ls", 1, ScriptedSearch({ it == 0 }, start = 100.0) { sequence += 1 })
                .also { it.family = ArmFamily.LocalSearch },
            trackingWorker("cold", 2, ScriptedSearch({ false }) { sequence += 2 })
                .also { it.restartingSearch = true },
        )

        Portfolio(workers, fixedBandit(3, 0), reseedStaleThreshold = 0).apply {
            reproducible = true
            runTimeSource = TestTimeSource()
        }.use { it.minimize(ExecutionControl { sequence.size >= 4 }) }

        assertEquals(listOf(0, 0, 1, 0), sequence)
    }

    @Test
    fun `a faulted probe establishing the first solution should not schedule improving probe continuation`() {
        for (faulted in listOf(false, true)) {
            val arms = List(2) { SchedulingArm(ArmFamily.Backtrack, emptySet(), restartingSearch = true) }
            val roster = SchedulingRoster(
                arms,
                Array(2) { ArmSnapshot(hasResumableSearch = true) },
                BooleanArray(2),
                BooleanArray(2),
            )
            val limits = SliceLimits(1, 10, 10, 100, 1.5)
            val settings = SchedulerSettings(limits, TestTimeSource(), lanes = 1, workScheduled = true)
            val scheduler = PortfolioScheduler(roster, settings, fixedBandit(2, 0))

            repeat(2) {
                val claim = checkNotNull(scheduler.claim(0))
                assertEquals(0, claim.arm)
                scheduler.settle(claim, null, newSearch = claim.initialProbe, work = claim.sliceWork, failed = false,
                    initializationCancelled = false)
                scheduler.finish(claim, 0L)
            }

            val probe = checkNotNull(scheduler.claim(0))
            assertEquals(1, probe.arm)
            probe.foundFirst = true
            probe.improved = true
            if (faulted) probe.fault = "refuted"
            scheduler.endFeasibilityCoverage()
            scheduler.incumbentImproved(1)
            scheduler.startImprovementPhase()
            scheduler.settle(probe, null, newSearch = true, work = probe.sliceWork, failed = false,
                initializationCancelled = false)
            scheduler.finish(probe, 0L)

            val next = checkNotNull(scheduler.claim(0))
            assertEquals(if (faulted) 0 else 1, next.arm)
        }
    }
}
