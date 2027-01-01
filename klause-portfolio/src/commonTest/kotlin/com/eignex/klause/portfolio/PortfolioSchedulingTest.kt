package com.eignex.klause.portfolio

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.engine.IncumbentBootstrapSearch
import com.eignex.klause.engine.ReseedGuard
import com.eignex.klause.engine.ResumableOptimizer
import com.eignex.klause.engine.ResumableSearch
import com.eignex.klause.engine.ResumableSolve
import com.eignex.klause.engine.SearchInitializationCancelled
import com.eignex.klause.engine.StatelessSession
import com.eignex.klause.engine.ownSearch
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

class PortfolioSchedulingTest {
    private fun workSearch(step: (Int, Slice) -> Pair<Long, MinimizeResult?>): ResumableSearch =
        object : SlicedSearch() {
            override var work: Long = 0L
                private set

            override fun advance(slice: Slice): MinimizeResult? {
                val (w, result) = step(sliceCount, slice)
                work += w
                return result
            }
        }

    @Test
    fun `atomic optimization opening should survive an expired probe`() {
        val clock = TestTimeSource()
        val slices = mutableListOf<Long>()
        val handle = object : SlicedSearch() {
            override fun advance(slice: Slice): MinimizeResult {
                slices += slice.millis
                return MinimizeResult.Unknown(TerminationReason.BudgetExhausted)
            }
        }
        val optimizer = object : ResumableOptimizer<BacktrackParams> by TrackingResumableOptimizer(handle) {
            override fun resumable(objective: Objective, params: BacktrackParams): ResumableSearch {
                clock += 2.seconds
                if (params.cancellation()) throw SearchInitializationCancelled(SolveStats.EMPTY, 1)
                return handle
            }
        }
        val native = PortfolioWorker.of(
            "native", 0, StatelessSession(optimizer), BacktrackParams(randomSeed = 0L), LinearObjective(),
        ).also { it.atomicOptimizationOpening = true }
        val peer =
            trackingWorker("peer", 1, TrackingResumableSearch(MinimizeResult.Unknown(TerminationReason.Cancelled)))

        Portfolio.thompson(listOf(native, peer), baseSliceMillis = 1).also { it.runTimeSource = clock }.use {
            it.minimize(ExecutionControl.until(clock.markNow() + 10.seconds))
        }
        assertTrue(slices.single() > 0L)
    }

    @Test
    fun `complete search should reach improvements beyond non improving segments`() {
        for (restarting in listOf(false, true)) {
            for (threshold in listOf(1, 3)) {
                var slices = 0
                val worker = PortfolioWorker.ofMinimize(
                    "complete", 0, resumable = { ScriptedSearch({ it == 0 || it == 5 }) { slices++ } },
                ) { _, _, _, _ -> error("resumable required") }.also { it.restartingSearch = restarting }
                val result = Portfolio.thompson(listOf(worker), reseedStaleThreshold = threshold).use {
                    it.minimize(ExecutionControl { slices >= 10 })
                }
                assertEquals(998.0, assertIs<MinimizeResult.BestFound>(result).objectiveValue)
            }
        }
    }

    @Test
    fun `a silent complete arm should reach its first witness despite a competing bandit preference`() {
        val clock = TestTimeSource()
        val slices = IntArray(2)
        val workers = listOf(
            trackingWorker("preferred", 0, ScriptedSearch({ false }) {
                slices[0]++
                clock += 10.milliseconds
            }),
            trackingWorker("finder", 1, ScriptedSearch({ it == 2 }) {
                slices[1]++
                clock += 10.milliseconds
            }),
        )
        val result = Portfolio(workers, fixedBandit(2, 0)).also { it.runTimeSource = clock }.use {
            it.minimize(ExecutionControl { slices.sum() >= 8 })
        }
        assertEquals(999.0, assertIs<MinimizeResult.WithSample>(result).objectiveValue)
    }

    @Test
    fun `repeated heuristic preparation should preserve elapsed opportunity for silent complete search`() {
        val clock = TestTimeSource()
        val elapsed = LongArray(2)
        val complete = TrackingResumableSearch(null, onRun = {
            elapsed[0] += 10L
            clock += 10.milliseconds
        })
        val preparing = TrackingResumableSearch(
            null, onRun = {
                elapsed[1] += 500L
                clock += 500.milliseconds
            }, preparationPending = true,
        )
        val workers = listOf(
            trackingWorker("complete", 0, complete),
            trackingWorker("preparing", 1, preparing).also { it.family = ArmFamily.LocalSearch },
        )
        val result = Portfolio.thompson(workers, seed = 3L).also { it.runTimeSource = clock }.use {
            it.minimize(ExecutionControl { elapsed.sum() >= 6_000L })
        }
        assertIs<MinimizeResult.Unknown>(result)
        assertTrue(elapsed[0] >= (elapsed.sum() - 2_000L) / 2 - 500L)
        assertEquals(1, complete.closes)
        assertEquals(1, preparing.closes)
    }

    @Test
    fun `arms contributing proven floor or used shared clauses should take more of the run than idle peers`() {
        for (channel in listOf(Contribution.Floor, Contribution.Clause)) {
            val slices = IntArray(3)
            val floor = if (channel == Contribution.Floor) SharedObjectiveBound().also { it.publish(0.0) } else null
            val pools = SharedPools(clauses = null, cuts = null, bounds = floor)
            val finder = ScriptedSearch({ channel == Contribution.Clause || it == 0 }) {
                slices[0]++
                if (channel ==
                    Contribution.Clause) pools.contributions.note(Contribution.Clause, origin = 1, amount = 5.0)
            }
            val contributor = ScriptedSearch({ false }) {
                slices[1]++
                if (floor != null) pools.contributions.note(Contribution.Floor, 1, floor.publish(floor.current() + 1.0))
            }
            val idle = ScriptedSearch({ false }) { slices[2]++ }
            val workers = listOf(finder, contributor, idle).mapIndexed { arm, search ->
                trackingWorker("arm$arm", arm, search).also {
                    it.sharedPools = pools
                    it.sharing = setOf(channel)
                }
            }
            var polls = 0
            Portfolio.thompson(workers).also { it.runTimeSource = TestTimeSource() }.use {
                it.minimize(ExecutionControl { ++polls > 300 })
            }
            assertTrue(slices[1] > 3 * slices[2], "channel=$channel contributor=${slices[1]} idle=${slices[2]}")
        }
    }

    @Test
    fun `an overshooting slice should neither wipe peer bandit history nor bury the arm`() {
        val slicesA = IntArray(3)
        var objA = 1_000.0
        val workersA = listOf(
            trackingWorker("reliable", 0, workSearch { idx, s ->
                slicesA[0]++
                if (idx <= 30) s.publish(--objA)
                5_000L to null
            }),
            trackingWorker("idle", 1, workSearch { _, _ ->
                slicesA[1]++
                5_000L to null
            }),
            trackingWorker("overshoot", 2, workSearch { idx, _ ->
                slicesA[2]++
                if (idx ==
                    1) 5_000L to null else 10_000_000L to MinimizeResult.Unknown(TerminationReason.BudgetExhausted)
            }),
        ).onEach { it.restartingSearch = true }
        Portfolio.thompson(workersA, seed = 7L, baseSliceWork = 5_000L, maxSliceWork = 5_000L, sliceGrowth = 1.0,
            reseedStaleThreshold = 0).also { it.runTimeSource = TestTimeSource() }.use {
            it.minimize(ExecutionControl { slicesA.sum() >= 140 })
        }
        assertTrue(slicesA[0] > 3 * slicesA[1])

        val slicesB = IntArray(2)
        var objB = 500.0
        val workersB = listOf(
            trackingWorker("idle", 0, workSearch { idx, s ->
                slicesB[0]++
                if (idx == 1) s.publish(1_000.0)
                5_000L to null
            }),
            trackingWorker("recovering", 1, workSearch { idx, s ->
                slicesB[1]++
                if (idx >= 3) s.publish(--objB)
                (if (idx == 2) 10_000_000L else 5_000L) to null
            }),
        ).onEach { it.restartingSearch = true }
        Portfolio.thompson(workersB, seed = 11L, baseSliceWork = 5_000L, maxSliceWork = 5_000L, sliceGrowth = 1.0,
            reseedStaleThreshold = 0).also { it.runTimeSource = TestTimeSource() }.use {
            it.minimize(ExecutionControl { slicesB.sum() >= 50 })
        }
        assertTrue(slicesB[1] > slicesB[0])
    }

    @Test
    fun `local search should cede share when stagnant or lowering violation post incumbent but win on obj gains`() {
        for (mode in listOf("pre-stagnant", "post-violation-only", "post-improving")) {
            val slices = IntArray(2)
            val heuristic = statsSearch(
                offers = { mode == "post-improving" && it > 0 },
                start = 500.0,
                onSlice = { slices[1]++ },
            ) {
                val violation = if (mode == "pre-stagnant") {
                    if (slices[1] < 3) 10.0 else 5.0
                } else {
                    100.0 / (slices[1] + 1)
                }
                SolveStats(ls = LocalSearchStats(moves = SumResult(slices[1] * 10.0), incumbentViolation = violation))
            }
            val complete = trackingWorker(
                "complete", 0, ScriptedSearch({ mode != "pre-stagnant" && it == 0 }, 1_000.0) { slices[0]++ },
            ).also { if (mode != "pre-stagnant") it.restartingSearch = true }
            val result = Portfolio.thompson(listOf(complete, lsWorker("heuristic", 1, heuristic)), seed = 3L)
                .also { it.runTimeSource = TestTimeSource() }
                .use { it.minimize(ExecutionControl { slices.sum() >= 200 }) }

            when (mode) {
                "pre-stagnant" -> {
                    assertIs<MinimizeResult.Unknown>(result)
                    assertTrue(slices[0] > 2 * slices[1])
                }

                "post-violation-only" -> {
                    assertIs<MinimizeResult.BestFound>(result)
                    assertTrue(slices[0] > 2 * slices[1])
                }

                else -> {
                    assertTrue(assertIs<MinimizeResult.BestFound>(result).objectiveValue < 500.0)
                    assertTrue(slices[1] > 2 * slices[0])
                }
            }
        }
    }

    @Test
    fun `cancelled heuristic initialization should preserve feasibility feedback regardless of charged work`() {
        val schedules = listOf(0L, 17L).map { initialWork ->
            val visits = ArrayList<Int>()
            var moves = 0
            val heuristic = statsSearch(onSlice = {
                visits += 1
                moves++
            }) {
                SolveStats(ls = LocalSearchStats(moves = SumResult(moves * 10.0)))
            }
            val workers = listOf(
                trackingWorker("complete", 0, ScriptedSearch({ false }) { visits += 0 }),
                lsWorker("heuristic", 1, heuristic),
                PortfolioWorker.ofMinimize("opening", 2, countsInstructions = true, resumable = {
                    visits += 2
                    throw SearchInitializationCancelled(SolveStats.EMPTY, initialWork)
                }) { _, _, _, _ -> error("cancelled initialization must retire") },
            )
            Portfolio(workers, fixedBandit(workers.size, 0)).also { it.runTimeSource = TestTimeSource() }.use {
                it.minimize(ExecutionControl { visits.size >= 200 })
            }
            visits
        }
        assertEquals(schedules.first(), schedules.last())
    }

    @Test
    fun `a resumable satisfaction walk closing the violation gap should respect its faster peer`() {
        val clock = TestTimeSource()
        val turns = mutableListOf<Long>()
        val workers = List(2) { arm ->
            val handle = object : ResumableSolve {
                override val isDone: Boolean get() = false
                override var work = 0L
                    private set
                override val stats: SolveStats
                    get() = SolveStats(
                        ls = LocalSearchStats(
                            moves = SumResult(work.toDouble()),
                            incumbentViolation = if (arm == 0) 10.0 else if (work < 2L) 100.0 else 1.0,
                        ),
                    )

                override fun runSlice(global: ExecutionControl, sliceMillis: Long, sliceNodes: Long): SolveResult? {
                    turns += sliceMillis
                    clock += sliceMillis.milliseconds
                    work += if (arm == 0) 100L else 1L
                    return null
                }
            }
            PortfolioWorker.ofSolve("walk$arm", arm, countsInstructions = true, resumable = { handle }) { _, _ ->
                error("resumable required")
            }
        }
        Portfolio(workers, fixedBandit(2, 1), lsInstructionsPerWork = 1.0).also { it.runTimeSource = clock }.use {
            it.solve(ExecutionControl { turns.size >= 4 })
        }
        assertTrue(turns[3] <= turns.first())
    }

    @Test
    fun `stagnant feasibility search should cede family share regardless of the local search arm count`() {
        for (locals in listOf(1, 8)) {
            val slices = IntArray(locals + 1)
            val workers = List(locals + 1) { arm ->
                PortfolioWorker.ofSolve("arm$arm", arm) { _, _ ->
                    slices[arm]++
                    SolveResult.Unknown(TerminationReason.BudgetExhausted)
                }.also { if (arm > 0) it.family = ArmFamily.LocalSearch }
            }
            Portfolio.thompson(workers, seed = 3L).use { it.solve(ExecutionControl { slices.sum() >= 1_000 }) }
            assertTrue(slices.drop(1).sum().toDouble() / slices.sum() < 0.35)
        }
    }

    @Test
    fun `an accepted incumbent should end feasibility coverage`() {
        val clock = TestTimeSource()
        val elapsed = LongArray(2)
        val workers = listOf(
            trackingWorker("complete", 0, ScriptedSearch({ false }) {
                elapsed[0] += 10L
                clock += 10.milliseconds
            }),
            trackingWorker("improver", 1, ScriptedSearch({ true }) {
                elapsed[1] += 500L
                clock += 500.milliseconds
            })
                .also { it.family = ArmFamily.LocalSearch },
        )
        var checks = 0
        val result = Portfolio.thompson(workers, seed = 3L, witnessCheck = { _, _ ->
            checks++
            null
        })
            .also { it.runTimeSource = clock }
            .use { it.minimize(ExecutionControl { elapsed.sum() >= 6_000L }) }
        assertIs<MinimizeResult.BestFound>(result)
        assertTrue(checks > 0 && elapsed[0] < 500L)
    }

    @Test
    fun `an accepted incumbent should yield lead to a consistently improving peer`() {
        val slices = IntArray(2)
        val pair = listOf(
            trackingWorker("finder", 0, ScriptedSearch({ it == 0 }, 1_000.0) { slices[0]++ }),
            trackingWorker("improver", 1, ScriptedSearch({ it > 0 }, 500.0) { slices[1]++ }),
        )
        var polls = 0
        Portfolio.thompson(pair, seed = 3L).also { it.runTimeSource = TestTimeSource() }.use {
            it.minimize(ExecutionControl { ++polls > 100 })
        }
        assertTrue(slices[1] > 3 * slices[0])
    }

    @Test
    fun `deferred variants should admit on first incumbent`() {
        val slices = IntArray(2)
        val variant = ScriptedSearch({ true }, start = 500.0) { slices[1]++ }
        val admit = Portfolio.thompson(
            listOf(
                trackingWorker("finder", 0, ScriptedSearch({ it == 2 }) { slices[0]++ }),
                trackingWorker("variant", 1, variant).also { it.improvementOnly = true },
            ),
            baseSliceWork = 7L,
        ).use { it.minimize(ExecutionControl { slices[1] >= 1 }) }
        assertEquals(499.0, assertIs<MinimizeResult.WithSample>(admit).objectiveValue)
        assertEquals(7L, variant.work)
        assertEquals(listOf(3, 1), slices.toList())
    }

    @Test
    fun `deferred variants should admit when primary pool retires`() {
        val retired = Portfolio.thompson(
            listOf(
                trackingWorker(
                    "unfinished",
                    0,
                    TrackingResumableSearch(MinimizeResult.Unknown(TerminationReason.BudgetExhausted)),
                ),
                trackingWorker(
                    "deferred", 1,
                    TrackingResumableSearch(MinimizeResult.Optimal(Sample(BooleanArray(0), LongArray(0)), 3.0)),
                ).also { it.improvementOnly = true },
            ),
        ).use { it.minimize() }
        assertEquals(3.0, assertIs<MinimizeResult.Optimal>(retired).objectiveValue)
    }

    @Test
    fun `deferred variants should not alter the first solution schedule`() {
        val schedules = listOf(0, 4, 8).map { variants ->
            val chosen = ArrayList<Int>()
            val workers = List(variants + 2) { arm ->
                PortfolioWorker.ofSolve("arm$arm", arm) { _, _ ->
                    chosen += arm
                    SolveResult.Unknown(TerminationReason.BudgetExhausted)
                }.also {
                    if (arm > 0) it.family = ArmFamily.LocalSearch
                    it.improvementOnly = arm >= 2
                }
            }
            Portfolio.thompson(workers, seed = 3L).use { it.solve(ExecutionControl { chosen.size >= 100 }) }
            chosen
        }
        assertEquals(schedules[0], schedules[1])
        assertEquals(schedules[0], schedules[2])
    }

    @Test
    fun `the first incumbent should release a feasibility only reservation`() {
        for (feasibilityOnly in listOf(false, true)) {
            val clock = TestTimeSource()
            val reached = ArrayList<Int>()
            val workers = listOf(
                trackingWorker("finder", 0, ScriptedSearch({ it == 0 }) {
                    reached += 0
                    clock += 1.milliseconds
                }),
                trackingWorker("improver", 1, TrackingResumableSearch(null, onRun = {
                    reached += 1
                    clock +=
                        1.milliseconds
                })),
            ).onEach { it.restartingSearch = true }
            Portfolio(workers, fixedBandit(2, 1), minShares = doubleArrayOf(1.0, 0.0))
                .also { it.runTimeSource = clock }
                .use {
                    it.reserveBeforeIncumbentOnly = feasibilityOnly
                    it.minimize(ExecutionControl { reached.size >= 4 })
                }
            assertEquals(listOf(0, 0, 1, if (feasibilityOnly) 1 else 0), reached)
        }
    }

    @Test
    fun `incumbent probes should continue post witness only after progress`() {
        for (productive in listOf(false, true)) {
            val reached = ArrayList<Int>()
            val workers = listOf(
                trackingWorker("finder", 0, ScriptedSearch({ it == 0 }) { reached += 0 }),
                trackingWorker("probe", 1, ScriptedSearch({ productive && it == 0 }, 500.0) { reached += 1 }),
            )
            val result = Portfolio(workers, fixedBandit(2, 1), maxSliceWork = 5_000L)
                .also { it.runTimeSource = TestTimeSource() }
                .use {
                    it.incumbentProbeArms = setOf(1)
                    it.minimize(ExecutionControl { reached.size >= 16 })
                }
            assertIs<MinimizeResult.BestFound>(result)
            if (productive) {
                assertEquals(listOf(0, 0) + List(14) { 1 }, reached)
            } else {
                assertEquals(listOf(0, 0), reached.takeLast(2))
            }
        }
    }

    @Test
    fun `incumbent probes should retain pre witness minimum share`() {
        val slices = IntArray(2)
        val preWitness = Portfolio.thompson(
            listOf(
                trackingWorker("finder", 0, ScriptedSearch({ false }) { slices[0]++ }),
                trackingWorker("probe", 1, ScriptedSearch({ it == 2 }) { slices[1]++ }),
            ),
            minShares = doubleArrayOf(0.0, 1.0),
        ).use {
            it.incumbentProbeArms = setOf(1)
            it.minimize(ExecutionControl { slices.sum() >= 5 })
        }
        assertIs<MinimizeResult.BestFound>(preWitness)
        assertEquals(4, slices[1])
    }

    @Test
    fun `first witness workers should retire after either sibling supplies an incumbent`() {
        val point =
            MinimizeResult.BestFound(Sample(BooleanArray(0), LongArray(0)), 0.0, TerminationReason.BudgetExhausted)
        for (helperFindsFirst in listOf(false, true)) {
            var helperSlices = 0
            var siblingSlices = 0
            val helper = TrackingResumableSearch(null, point.takeIf { helperFindsFirst }, onRun = { helperSlices++ })
            val sibling = TrackingResumableSearch(null, point, onRun = { siblingSlices++ })
            val workers = listOf(
                trackingWorker("helper", 0, helper).also { it.firstWitnessOnly = true },
                trackingWorker("sibling", 1, sibling),
            )
            assertIs<MinimizeResult.BestFound>(
                Portfolio.thompson(workers).use { it.minimize(ExecutionControl { siblingSlices >= 3 }) },
            )
            assertEquals(1, helperSlices)
            assertEquals(3, siblingSlices)
            assertEquals(1, helper.closes)
            assertEquals(1, sibling.closes)
        }
    }

    @Test
    fun `only pending bootstrap should resume before the first incumbent after sibling admission`() {
        for (bootstrapSlices in listOf(0, 1, 2)) {
            val order = mutableListOf<Int>()
            var opened = 0
            val handle = object : SlicedSearch(), IncumbentBootstrapSearch {
                override val bootstrapPending: Boolean get() = sliceCount < bootstrapSlices
                override fun advance(slice: Slice): MinimizeResult? {
                    order += 0
                    if (sliceCount == 2) slice.publish(0.0)
                    return null
                }
            }
            val workers = listOf(
                PortfolioWorker.ofMinimize("bootstrap", 0, resumable = {
                    opened++
                    handle
                }) { _, _, _, _ ->
                    error("resumable required")
                }.also { it.family = ArmFamily.Lns },
            ) + List(2) { sibling ->
                val arm = sibling + 1
                val h = statsSearch(onSlice = { order += arm }) {
                    SolveStats(ls = LocalSearchStats(moves = SumResult(1.0)))
                }
                trackingWorker("sibling$arm", arm, h).also { it.family = ArmFamily.LocalSearch }
            }
            val result = Portfolio(workers, fixedBandit(workers.size, 0)).use {
                it.minimize(ExecutionControl { order.size >= 4 })
            }
            assertEquals(listOf(0, 1, if (bootstrapSlices == 2) 0 else 1, 2), order)
            assertEquals(bootstrapSlices == 2, result is MinimizeResult.BestFound)
            assertEquals(1, opened)
            assertEquals(1, handle.closes)
        }
    }

    @Test
    fun `unfinished preparation should rotate fairly across peers`() {
        val order = mutableListOf<Int>()
        val rotating = List(3) { arm ->
            lsWorker("preparing$arm", arm, TrackingResumableSearch(null, onRun = { order += arm }))
        }
        Portfolio.thompson(rotating).use { it.minimize(ExecutionControl { order.size >= 10 }) }
        assertEquals(listOf(0, 1, 2, 0, 1, 2), order.drop(4))
    }

    @Test
    fun `unfinished preparation should respect reseed guards across stale thresholds`() {
        for (threshold in listOf(1, 3)) {
            var slices = 0
            val worker = PortfolioWorker.ofMinimize("preparing", 0, resumable = {
                val src = ScriptedSearch({ it == 0 || it == 5 }) { slices++ }
                ownSearch(object : ResumableSearch by src, ReseedGuard {
                    override val canReseed: Boolean get() = slices >= 6
                }) {}
            }) { _, _, _, _ -> error("resumable required") }.also { it.family = ArmFamily.LocalSearch }
            val result = Portfolio.thompson(listOf(worker), reseedStaleThreshold = threshold).use {
                it.minimize(ExecutionControl { slices >= 6 })
            }
            assertEquals(998.0, assertIs<MinimizeResult.BestFound>(result).objectiveValue)
        }
    }

    @Test
    fun `unfinished preparation should respect continuation and peer minimum shares`() {
        for (reservedPeer in listOf(false, true)) {
            val slices = IntArray(2)
            val src = ScriptedSearch({ it == 0 || it == 5 }) { slices[0]++ }
            val preparing = ownSearch(object : ResumableSearch by src, ReseedGuard {
                override val canReseed: Boolean get() = !reservedPeer && slices[0] >= 6
                override val canContinuePreparation: Boolean get() = reservedPeer || slices[0] < 6
            }) {}
            val workers = listOf(
                trackingWorker("preparing", 0, preparing),
                trackingWorker("peer", 1, ScriptedSearch({ false }) { slices[1]++ }),
            )
            val portfolio = if (reservedPeer) {
                Portfolio.thompson(workers, minShares = doubleArrayOf(0.0, 1.0))
            } else {
                Portfolio(workers, fixedBandit(2, 1)).also { it.runTimeSource = TestTimeSource() }
            }
            val result = portfolio.use { it.minimize(ExecutionControl { slices.sum() >= 8 }) }
            assertEquals(if (reservedPeer) 999.0 else 998.0, assertIs<MinimizeResult.BestFound>(result).objectiveValue)
            assertEquals(if (reservedPeer) listOf(1, 7) else listOf(6, 2), slices.toList())
        }
    }
}
