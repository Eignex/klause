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
    private val emptySample = Sample(BooleanArray(0), LongArray(0))

    private fun fastStartPortfolio(
        workers: List<PortfolioWorker>,
        clock: TestTimeSource,
        seed: Long = 0L,
        reseedStaleThreshold: Int = 2,
    ) = Portfolio.thompson(
        workers,
        seed = seed,
        baseSliceMillis = 2_000L,
        probeSliceMillis = 300L,
        baseSliceWork = 5_000L,
        maxSliceWork = 150_000L,
        reseedStaleThreshold = reseedStaleThreshold,
    ).also { it.runTimeSource = clock }

    @Test
    fun `seat zero opening and incremental preparation should be excluded from its fast start window`() {
        for (incremental in listOf(false, true)) {
            val clock = TestTimeSource()
            val coldVisits = IntArray(2)
            var slices = 0
            val handle = object : SlicedSearch() {
                override val preparationPending: Boolean get() = incremental && slices == 0
                override var work: Long = 0L
                    private set

                override fun advance(slice: Slice): MinimizeResult? {
                    slices++
                    clock += (if (incremental) 250L else 200L).milliseconds
                    work += if (incremental) 2_000L else 100L
                    return if (slices == 3) MinimizeResult.Optimal(emptySample, 10.0) else null
                }
            }
            val seatZero = if (incremental) {
                trackingWorker("seat0", 0, handle)
            } else {
                val optimizer = object : ResumableOptimizer<BacktrackParams> by TrackingResumableOptimizer(handle) {
                    override fun resumable(objective: Objective, params: BacktrackParams): ResumableSearch {
                        clock += 500.milliseconds
                        return handle
                    }
                }
                PortfolioWorker.of(
                    "seat0", 0, StatelessSession(optimizer), BacktrackParams(randomSeed = 0L), LinearObjective(),
                ).also { it.atomicOptimizationOpening = true }
            }
            val cold = List(2) { i ->
                trackingWorker("cold${i + 1}", i + 1, TrackingResumableSearch(null, onRun = {
                    coldVisits[i]++
                    clock += 300.milliseconds
                }))
            }
            val result = fastStartPortfolio(listOf(seatZero) + cold, clock).use {
                it.minimize(ExecutionControl.until(clock.markNow() + 60.seconds))
            }
            assertEquals(10.0, assertIs<MinimizeResult.Optimal>(result).objectiveValue)
            assertTrue(coldVisits.all { it == 0 }, "incremental=$incremental")
        }
    }

    @Test
    fun `rapid progress on seat zero should extend grace while silent seat zero wakes cold arms`() {
        for (progressing in listOf(true, false)) {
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
                    return if (slices == 4) MinimizeResult.Optimal(emptySample, 96.0) else null
                }
            }
            val cold = TrackingResumableSearch(null, onRun = {
                coldVisits++
                clock += 300.milliseconds
            })
            val workers = listOf(trackingWorker("seat0", 0, seatZero), trackingWorker("cold1", 1, cold))
            val result = fastStartPortfolio(workers, clock, reseedStaleThreshold = 0).use {
                it.minimize(ExecutionControl.until(clock.markNow() + 60.seconds))
            }
            assertIs<MinimizeResult.Optimal>(result)
            assertEquals(progressing, coldVisits == 0, "progressing=$progressing")
        }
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
        fastStartPortfolio(workers, clock, reseedStaleThreshold = 0).use {
            it.minimize(ExecutionControl { (0..3).all { arm -> arm in sequence } || sequence.size >= 20 })
        }
        val firstWake = (0..3).map { sequence.indexOf(it) }
        assertTrue(firstWake.all { it >= 0 })
        assertTrue(firstWake[0] < firstWake[1] && firstWake[1] < firstWake[2] && firstWake[2] < firstWake[3])
        assertTrue(firstWake[1] > 1 && firstWake[2] > firstWake[1] + 1 && firstWake[3] > firstWake[2] + 1)
        assertTrue(sequence.subList(firstWake[1] + 1, firstWake[2]).all { it in setOf(0, 1) })
        assertTrue(sequence.subList(firstWake[2] + 1, firstWake[3]).all { it in setOf(0, 1, 2) })
    }

    @Test
    fun `stuck preparation on seat zero should cap fast start and wake cold arms`() {
        val clock = TestTimeSource()
        val sequence = ArrayList<Int>()
        val workers = listOf(
            trackingWorker(
                "stuck", 0,
                TrackingResumableSearch(null, onRun = {
                    sequence += 0
                    clock += 300.milliseconds
                }, preparationPending = true),
            ),
            trackingWorker("cold", 1, TrackingResumableSearch(null, onRun = {
                sequence += 1
                clock += 300.milliseconds
            })),
        )
        fastStartPortfolio(workers, clock).use {
            it.minimize(ExecutionControl { 1 in sequence || sequence.size >= 16 })
        }
        assertTrue(1 in sequence && sequence.indexOf(1) > 0)
    }

    @Test
    fun `work scheduled fast start and staggered wakeups should ignore clock durations`() {
        val schedules = listOf(1L to 5L, 2_000L to 17L).map { (arm0Ms, arm1Ms) ->
            val clock = TestTimeSource()
            val sequence = ArrayList<Int>()
            val workers = List(4) { arm ->
                trackingWorker(
                    "arm$arm",
                    arm,
                    ScriptedSearch({ arm == 0 && it == 0 }) {
                        sequence += arm
                        clock += (if (arm == 0) arm0Ms else if (arm == 1) arm1Ms else 3L).milliseconds
                    },
                )
            }
            Portfolio.thompson(
                workers, seed = 0L, baseSliceMillis = 2_000L, probeSliceMillis = 300L,
                baseSliceWork = 10L, maxSliceWork = 100L, reseedStaleThreshold = 0,
            ).apply {
                reproducible = true
                runTimeSource = clock
            }.use { it.minimize(ExecutionControl { sequence.size >= 12 }) }
            sequence
        }
        assertEquals(schedules[0], schedules[1])
        val firstWake = (0..2).map { schedules[0].indexOf(it) }
        assertTrue(firstWake.all { it >= 0 } && firstWake[1] > 1 && firstWake[2] > firstWake[1] + 1)
    }

    @Test
    fun `observable seat zero should stay alone on rapid violation drops and wake peers on stall`() {
        for (rapidDrop in listOf(true, false)) {
            val clock = TestTimeSource()
            var lsSlices = 0
            var btSlices = 0
            val lsHandle = object : ResumableSolve {
                override val isDone: Boolean get() = false
                override var work: Long = 0L
                    private set
                override val stats: SolveStats
                    get() = SolveStats(
                        ls = LocalSearchStats(
                            moves = SumResult(work.toDouble()),
                            incumbentViolation = when {
                                lsSlices <= 1 -> 100.0
                                rapidDrop -> 100.0 / (1 shl (lsSlices - 1))
                                else -> 99.0
                            },
                        ),
                    )

                override fun runSlice(global: ExecutionControl, sliceMillis: Long, sliceNodes: Long): SolveResult? {
                    lsSlices++
                    clock += 150.milliseconds
                    work += 2_500L
                    return if (lsSlices == 3) SolveResult.Sat(emptySample) else null
                }
            }
            val btHandle = object : ResumableSolve {
                override val isDone: Boolean get() = false
                override var work: Long = 0L
                    private set
                override val stats: SolveStats get() = SolveStats.EMPTY
                override fun runSlice(global: ExecutionControl, sliceMillis: Long, sliceNodes: Long): SolveResult {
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
                PortfolioWorker.ofSolve("bt1", 1, resumable = { btHandle }) { _, _ -> error("resumable required") },
            )
            val result = Portfolio(
                workers, fixedBandit(2, 1), baseSliceMillis = 2_000L, probeSliceMillis = 300L,
                baseSliceWork = 5_000L, maxSliceWork = 150_000L, lsInstructionsPerWork = 1.0,
            ).also { it.runTimeSource = clock }.use {
                it.solve(ExecutionControl.until(clock.markNow() + 60.seconds))
            }
            assertIs<SolveResult.Sat>(result)
            assertEquals(rapidDrop, btSlices == 0, "rapidDrop=$rapidDrop")
        }
    }

    @Test
    fun `interrupted preparation and warm turns should still wake cold arms`() {
        val limits = SliceLimits(100, 1_000, 100, 1_000, 1.5, probeMillis = 100, probeWork = 100)
        for (preparing in listOf(true, false)) {
            val count = if (preparing) 2 else 3
            val target = count - 1
            val stepWork = if (preparing) 20L else 25L
            val scheduler = testScheduler(
                List(count) { SchedulingArm(ArmFamily.Backtrack, emptySet()) },
                preparing = preparing,
                limits = limits,
            )
            val cap = TurnCap(workLeft = stepWork, decisionLeft = stepWork, millisLeft = Long.MAX_VALUE)
            val claimed = ArrayList<Int>()
            while (target !in claimed && claimed.size < 40) {
                val c = checkNotNull(scheduler.claim(0, cap))
                claimed += c.arm
                if (preparing) {
                    c.preparing = true
                    c.preparationPendingAfter = true
                }
                scheduler.settle(SegmentOutcome(c, c.initialProbe, stepWork, null, turnInterrupted = true), null)
                scheduler.finish(c, 0L)
            }
            assertTrue(target in claimed, "preparing=$preparing")
        }
    }
}
