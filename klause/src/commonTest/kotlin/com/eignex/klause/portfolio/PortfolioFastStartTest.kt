package com.eignex.klause.portfolio

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.engine.ResumableOptimizer
import com.eignex.klause.engine.ResumableSearch
import com.eignex.klause.engine.ResumableSolve
import com.eignex.klause.engine.StatelessSession
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.result.SolveResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.objective.Objective
import com.eignex.klause.stats.LocalSearchStats
import com.eignex.klause.stats.SolveStats
import com.eignex.klause.util.ExecutionControl
import com.eignex.kumulant.stat.summary.SumResult
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertTrue
import kotlin.time.Duration.Companion.milliseconds
import kotlin.time.Duration.Companion.seconds
import kotlin.time.TestTimeSource

class PortfolioFastStartTest {
    @Test
    fun `seat zero opening preparation should be excluded from its fast start window`() {
        val clock = TestTimeSource()
        val sample = Sample(BooleanArray(0), LongArray(0))
        val coldOpens = IntArray(3)
        var seatZeroSlices = 0
        val handle = object : SlicedSearch() {
            override var work: Long = 0L
                private set

            override fun advance(slice: Slice): MinimizeResult? {
                seatZeroSlices++
                clock += 200.milliseconds
                work += 100L
                return if (seatZeroSlices == 3) MinimizeResult.Optimal(sample, 10.0) else null
            }
        }
        val optimizer = object : ResumableOptimizer<BacktrackParams> by TrackingResumableOptimizer(handle) {
            override fun resumable(objective: Objective, params: BacktrackParams): ResumableSearch {
                clock += 500.milliseconds
                return handle
            }
        }
        val seatZero = PortfolioWorker.of(
            "seat0", 0, StatelessSession(optimizer), BacktrackParams(randomSeed = 0L), LinearObjective(),
        ).also { it.atomicOptimizationOpening = true }
        val coldArms = List(3) { index ->
            val arm = index + 1
            PortfolioWorker.ofMinimize("cold$arm", arm, resumable = {
                coldOpens[index]++
                TrackingResumableSearch(null)
            }) { _, _, _, _ -> error("resumable required") }
        }

        val result = Portfolio.thompson(
            listOf(seatZero) + coldArms,
            baseSliceMillis = 2_000L,
            probeSliceMillis = 300L,
            baseSliceWork = 5_000L,
            maxSliceWork = 150_000L,
        ).also { it.runTimeSource = clock }.use {
            it.minimize(ExecutionControl.until(clock.markNow() + 60.seconds))
        }

        assertEquals(10.0, assertIs<MinimizeResult.Optimal>(result).objectiveValue)
        assertTrue(coldOpens.all { it == 0 })
    }

    @Test
    fun `seat zero incremental preparation should not consume its fast start search window`() {
        val clock = TestTimeSource()
        val sample = Sample(BooleanArray(0), LongArray(0))
        val coldVisits = IntArray(2)
        var seatZeroSlices = 0
        val handle = object : SlicedSearch() {
            override val preparationPending: Boolean get() = seatZeroSlices == 0
            override var work: Long = 0L
                private set

            override fun advance(slice: Slice): MinimizeResult? {
                seatZeroSlices++
                clock += 250.milliseconds
                work += 2_000L
                return if (seatZeroSlices == 3) MinimizeResult.Optimal(sample, 4.0) else null
            }
        }
        val workers = listOf(trackingWorker("seat0", 0, handle)) + List(2) { index ->
            trackingWorker("cold${index + 1}", index + 1, TrackingResumableSearch(null, onRun = {
                coldVisits[index]++
                clock += 300.milliseconds
            }))
        }

        val result = Portfolio.thompson(
            workers,
            baseSliceMillis = 2_000L,
            probeSliceMillis = 300L,
            baseSliceWork = 5_000L,
            maxSliceWork = 150_000L,
        ).also { it.runTimeSource = clock }.use {
            it.minimize(ExecutionControl.until(clock.markNow() + 60.seconds))
        }

        assertEquals(4.0, assertIs<MinimizeResult.Optimal>(result).objectiveValue)
        assertTrue(coldVisits.all { it == 0 })
    }

    @Test
    fun `rapid progress on seat zero should complete within extended grace without waking cold arms`() {
        val coldVisits = runSeatZeroGraceScenario(progressing = true)

        assertEquals(0, coldVisits)
    }

    @Test
    fun `silent seat zero exceeding base fast start window should wake cold arms`() {
        val coldVisits = runSeatZeroGraceScenario(progressing = false)

        assertTrue(coldVisits > 0)
    }

    private fun runSeatZeroGraceScenario(progressing: Boolean): Int {
        val sample = Sample(BooleanArray(0), LongArray(0))
        val clock = TestTimeSource()
        var coldVisits = 0
        var slices = 0
        val seatZero = object : SlicedSearch() {
            override var work: Long = 0L
                private set

            override fun advance(slice: Slice): MinimizeResult? {
                slices++
                clock += 300.milliseconds
                work += 5_000L
                if (progressing && slices <= 3) slice.publish(100.0 - slices)
                return if (slices == 4) MinimizeResult.Optimal(sample, 96.0) else null
            }
        }
        val cold = TrackingResumableSearch(null, onRun = {
            coldVisits++
            clock += 300.milliseconds
        })
        val workers = listOf(trackingWorker("seat0", 0, seatZero), trackingWorker("cold1", 1, cold))

        val result = Portfolio.thompson(
            workers,
            baseSliceMillis = 2_000L,
            probeSliceMillis = 300L,
            baseSliceWork = 5_000L,
            maxSliceWork = 150_000L,
            reseedStaleThreshold = 0,
        ).also { it.runTimeSource = clock }.use {
            it.minimize(ExecutionControl.until(clock.markNow() + 60.seconds))
        }

        assertIs<MinimizeResult.Optimal>(result)
        return coldVisits
    }

    @Test
    fun `a stalling seat zero should wake cold arms in staggered order`() {
        val clock = TestTimeSource()
        val sequence = ArrayList<Int>()
        val workers = List(4) { arm ->
            val handle = object : SlicedSearch() {
                override var work: Long = 0L
                    private set

                override fun advance(slice: Slice): MinimizeResult? {
                    sequence += arm
                    clock += 300.milliseconds
                    work += 5_000L
                    return null
                }
            }
            trackingWorker("arm$arm", arm, handle)
        }

        Portfolio.thompson(
            workers,
            seed = 0L,
            baseSliceMillis = 2_000L,
            probeSliceMillis = 300L,
            baseSliceWork = 5_000L,
            maxSliceWork = 150_000L,
            reseedStaleThreshold = 0,
        ).also { it.runTimeSource = clock }.use {
            it.minimize(ExecutionControl { (0..3).all { arm -> arm in sequence } || sequence.size >= 20 })
        }

        val firstWake = (0..3).map { sequence.indexOf(it) }
        assertTrue(firstWake.all { it >= 0 })
        assertTrue(firstWake[0] < firstWake[1] && firstWake[1] < firstWake[2] && firstWake[2] < firstWake[3])
        assertTrue(firstWake[1] > 1)
        assertTrue(firstWake[2] > firstWake[1] + 1)
        assertTrue(firstWake[3] > firstWake[2] + 1)
        assertTrue(sequence.subList(firstWake[1] + 1, firstWake[2]).all { it in setOf(0, 1) })
        assertTrue(sequence.subList(firstWake[2] + 1, firstWake[3]).all { it in setOf(0, 1, 2) })
    }

    @Test
    fun `stuck preparation on seat zero should cap fast start and wake cold arms`() {
        val clock = TestTimeSource()
        val sequence = ArrayList<Int>()
        val stuck = TrackingResumableSearch(null, onRun = {
            sequence += 0
            clock += 300.milliseconds
        }, preparationPending = true)
        val cold = TrackingResumableSearch(null, onRun = {
            sequence += 1
            clock += 300.milliseconds
        })
        val workers = listOf(trackingWorker("stuck", 0, stuck), trackingWorker("cold", 1, cold))

        Portfolio.thompson(
            workers,
            baseSliceMillis = 2_000L,
            probeSliceMillis = 300L,
            baseSliceWork = 5_000L,
            maxSliceWork = 150_000L,
        ).also { it.runTimeSource = clock }.use {
            it.minimize(ExecutionControl { 1 in sequence || sequence.size >= 16 })
        }

        assertTrue(1 in sequence)
        assertTrue(sequence.indexOf(1) > 0)
    }

    @Test
    fun `work scheduled fast start and staggered wakeups should ignore clock durations`() {
        val schedules = listOf(1L to 5L, 2_000L to 17L).map { (arm0Ms, arm1Ms) ->
            val clock = TestTimeSource()
            val sequence = ArrayList<Int>()
            val workers = List(4) { arm ->
                val handle = ScriptedSearch(
                    offers = { arm == 0 && it == 0 },
                    onSlice = {
                        sequence += arm
                        clock += (if (arm == 0) arm0Ms else if (arm == 1) arm1Ms else 3L).milliseconds
                    },
                )
                trackingWorker("arm$arm", arm, handle)
            }
            Portfolio.thompson(
                workers,
                seed = 0L,
                baseSliceMillis = 2_000L,
                probeSliceMillis = 300L,
                baseSliceWork = 10L,
                maxSliceWork = 100L,
                reseedStaleThreshold = 0,
            ).apply {
                reproducible = true
                runTimeSource = clock
            }.use { it.minimize(ExecutionControl { sequence.size >= 12 }) }
            sequence
        }

        assertEquals(schedules[0], schedules[1])
        val firstWake = (0..2).map { schedules[0].indexOf(it) }
        assertTrue(firstWake.all { it >= 0 })
        assertTrue(firstWake[1] > 1)
        assertTrue(firstWake[2] > firstWake[1] + 1)
    }

    @Test
    fun `observable seat zero making rapid violation drops should solve without waking peers`() {
        val coldRuns = runObservableViolationScenario(rapidDrop = true)

        assertEquals(0, coldRuns)
    }

    @Test
    fun `stalling observable seat zero should wake complete peers promptly`() {
        val coldRuns = runObservableViolationScenario(rapidDrop = false)

        assertTrue(coldRuns > 0)
    }

    private fun runObservableViolationScenario(rapidDrop: Boolean): Int {
        val sample = Sample(BooleanArray(0), LongArray(0))
        val clock = TestTimeSource()
        var lsSlices = 0
        var btSlices = 0
        val lsHandle = object : ResumableSolve {
            override val isDone: Boolean get() = false
            override var work: Long = 0L
                private set
            override val stats: SolveStats
                get() {
                    val violation = when {
                        lsSlices <= 1 -> 100.0
                        rapidDrop -> 100.0 / (1 shl (lsSlices - 1))
                        else -> 99.0
                    }
                    return SolveStats(ls = LocalSearchStats(
                        moves = SumResult(work.toDouble()),
                        incumbentViolation = violation,
                    ))
                }

            override fun runSlice(global: ExecutionControl, sliceMillis: Long, sliceNodes: Long): SolveResult? {
                lsSlices++
                clock += 150.milliseconds
                work += 2_500L
                return if (lsSlices == 3) SolveResult.Sat(sample) else null
            }
        }
        val btHandle = object : ResumableSolve {
            override val isDone: Boolean get() = false
            override var work: Long = 0L
                private set
            override val stats: SolveStats get() = SolveStats.EMPTY

            override fun runSlice(global: ExecutionControl, sliceMillis: Long, sliceNodes: Long): SolveResult? {
                btSlices++
                clock += 300.milliseconds
                work += 5_000L
                return SolveResult.Unknown(TerminationReason.BudgetExhausted)
            }
        }
        val workers = listOf(
            PortfolioWorker.ofSolve("ls0", 0, countsInstructions = true, resumable = { lsHandle }) { _, _ ->
                error("resumable required")
            }.also { it.family = ArmFamily.LocalSearch },
            PortfolioWorker.ofSolve("bt1", 1, resumable = { btHandle }) { _, _ ->
                error("resumable required")
            },
        )

        val result = Portfolio(
            workers,
            fixedBandit(2, 1),
            baseSliceMillis = 2_000L,
            probeSliceMillis = 300L,
            baseSliceWork = 5_000L,
            maxSliceWork = 150_000L,
            lsInstructionsPerWork = 1.0,
        ).also { it.runTimeSource = clock }.use {
            it.solve(ExecutionControl.until(clock.markNow() + 60.seconds))
        }

        assertIs<SolveResult.Sat>(result)
        return btSlices
    }

    @Test
    fun `interrupted preparation turns exceeding the fast start cap should wake cold arms`() {
        val arms = List(2) { SchedulingArm(ArmFamily.Backtrack, emptySet()) }
        val snapshots = Array(2) { ArmSnapshot(preparationPending = true, hasResumableSearch = true) }
        val roster = SchedulingRoster(arms, snapshots, BooleanArray(2), BooleanArray(2))
        val limits = SliceLimits(100, 1_000, 100, 1_000, 1.5, probeMillis = 100, probeWork = 100)
        val settings = SchedulerSettings(limits, TestTimeSource(), lanes = 1, workScheduled = true)
        val scheduler = PortfolioScheduler(roster, settings, fixedBandit(2, 0))
        val cap = TurnCap(workLeft = 20L, decisionLeft = 20L, millisLeft = Long.MAX_VALUE)
        val claimed = ArrayList<Int>()

        while (1 !in claimed && claimed.size < 40) {
            val claim = checkNotNull(scheduler.claim(0, cap))
            claimed += claim.arm
            claim.preparing = true
            claim.preparationPendingAfter = true
            scheduler.settle(claim, null, newSearch = claim.initialProbe, work = 20L, failed = false,
                initializationCancelled = false, turnInterrupted = true)
            scheduler.finish(claim, 0L)
        }

        assertTrue(1 in claimed)
    }

    @Test
    fun `interrupted warm turns should advance staggered cold arm wakeups`() {
        val arms = List(3) { SchedulingArm(ArmFamily.Backtrack, emptySet()) }
        val snapshots = Array(3) { ArmSnapshot(preparationPending = false, hasResumableSearch = true) }
        val roster = SchedulingRoster(arms, snapshots, BooleanArray(3), BooleanArray(3))
        val limits = SliceLimits(100, 1_000, 100, 1_000, 1.5, probeMillis = 100, probeWork = 100)
        val settings = SchedulerSettings(limits, TestTimeSource(), lanes = 1, workScheduled = true)
        val scheduler = PortfolioScheduler(roster, settings, fixedBandit(3, 0))
        val cap = TurnCap(workLeft = 25L, decisionLeft = 25L, millisLeft = Long.MAX_VALUE)
        val claimed = ArrayList<Int>()

        while (2 !in claimed && claimed.size < 40) {
            val claim = checkNotNull(scheduler.claim(0, cap))
            claimed += claim.arm
            scheduler.settle(claim, null, newSearch = claim.initialProbe, work = 25L, failed = false,
                initializationCancelled = false, turnInterrupted = true)
            scheduler.finish(claim, 0L)
        }

        assertTrue(2 in claimed)
    }
}
