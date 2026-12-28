package com.eignex.klause.portfolio

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.NodeBudget
import com.eignex.klause.engine.ResumableOptimizer
import com.eignex.klause.engine.ResumableSearch
import com.eignex.klause.engine.ResumableSolve
import com.eignex.klause.engine.SearchInitializationCancelled
import com.eignex.klause.engine.StatelessSession
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.result.SolveResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.objective.Objective
import com.eignex.klause.stats.LocalSearchStats
import com.eignex.klause.stats.LpStatsSink
import com.eignex.klause.stats.ProblemClass
import com.eignex.klause.stats.ProblemProfile
import com.eignex.klause.stats.SolveStats
import com.eignex.klause.util.ExecutionControl
import com.eignex.kumulant.bandit.UnivariateBandit
import com.eignex.kumulant.core.StatState
import com.eignex.kumulant.core.StateList
import com.eignex.kumulant.stat.summary.SumResult
import kotlin.random.Random
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertTrue
import kotlin.time.Duration.Companion.milliseconds
import kotlin.time.Duration.Companion.seconds
import kotlin.time.TestTimeSource

class PortfolioSchedulingTest {
    @Test
    fun `atomic optimization opening should survive an expired probe`() {
        val clock = TestTimeSource()
        val slices = mutableListOf<Long>()
        val finished = MinimizeResult.Unknown(TerminationReason.BudgetExhausted)
        val handle = object : SlicedSearch() {
            override fun advance(slice: Slice): MinimizeResult {
                slices += slice.millis
                return finished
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
            "native", 0, StatelessSession(optimizer), BacktrackParams(randomSeed = 0L), objective = LinearObjective(),
        ).also { it.atomicOptimizationOpening = true }
        val peer = trackingWorker(
            "peer", 1, TrackingResumableSearch(MinimizeResult.Unknown(TerminationReason.Cancelled)),
        )

        Portfolio.thompson(listOf(native, peer), baseSliceMillis = 1).also { it.runTimeSource = clock }.use {
            it.minimize(ExecutionControl.until(clock.markNow() + 10.seconds))
        }

        assertTrue(slices.single() > 0L)
    }

    @Test
    fun `non-restarting complete search should reach improvements beyond non-improving segments`() {
        for (threshold in listOf(1, 3)) {
            var slices = 0
            val worker = PortfolioWorker.ofMinimize(
                "complete",
                0,
                resumable = { ScriptedSearch({ it == 0 || it == 5 }) { slices++ } },
            ) { _, _, _, _ -> error("the retained handle must resume") }

            val result = Portfolio.thompson(listOf(worker), reseedStaleThreshold = threshold).use {
                it.minimize(ExecutionControl { slices >= 10 })
            }

            assertEquals(998.0, assertIs<MinimizeResult.BestFound>(result).objectiveValue)
        }
    }

    @Test
    fun `twelve useless arms should take a small share of the run`() {
        assertUselessArmShare(12)
    }

    private fun assertUselessArmShare(useless: Int) {
        val slices = IntArray(useless + 1)
        val workers = List(useless + 1) { arm ->
            trackingWorker("arm$arm", arm, ScriptedSearch({ arm == 0 }) { slices[arm]++ })
        }
        var polls = 0

        Portfolio.thompson(workers).also { it.runTimeSource = TestTimeSource() }.use {
            it.minimize(ExecutionControl { ++polls > 1_000 })
        }

        val share = slices.drop(1).sum().toDouble() / slices.sum()
        assertTrue(slices.sum() > workers.size)
        assertTrue(share < 0.05, "$useless useless arms took $share of the slices")
    }

    @Test
    fun `plateaued local search should cede the run to backtrack however many local search arms there are`() {
        val clock = TestTimeSource()
        val slices = IntArray(5)
        val workers = List(5) { arm ->
            trackingWorker("arm$arm", arm, ScriptedSearch({ arm == 0 && it == 0 }) {
                slices[arm]++
                clock += 1.milliseconds
            })
                .also { if (arm > 0) it.family = ArmFamily.LocalSearch }
        }

        Portfolio.thompson(workers).also { it.runTimeSource = clock }
            .use { it.minimize(ExecutionControl { slices.sum() >= 1_000 }) }

        assertEquals(1_000, slices.sum())
        assertTrue(slices[0] > slices.sum() / 2, "backtrack ran ${slices[0]} of ${slices.sum()} slices")
    }

    @Test
    fun `a silent complete arm should reach its first witness despite a competing bandit preference`() {
        val slices = IntArray(2)
        val workers = listOf(
            trackingWorker("preferred", 0, ScriptedSearch({ false }) { slices[0]++ }),
            trackingWorker("finder", 1, ScriptedSearch({ it == 2 }) { slices[1]++ }),
        )
        val bandit = fixedBandit(2, arm = 0)

        val result = Portfolio(workers, bandit).use {
            it.minimize(ExecutionControl { slices.sum() >= 8 })
        }

        assertEquals(999.0, assertIs<MinimizeResult.WithSample>(result).objectiveValue)
    }

    @Test
    fun `violation progress followed by stagnation should cede time before an accepted incumbent`() {
        val slices = IntArray(2)
        val source = ScriptedSearch({ false }) { slices[1]++ }
        val heuristic = object : ResumableSearch by source {
            override val stats: SolveStats
                get() = SolveStats(
                    ls = LocalSearchStats(
                        moves = SumResult(slices[1] * 10.0),
                        incumbentViolation = if (slices[1] < 3) 10.0 else 5.0,
                    ),
                )
        }
        val workers = listOf(
            trackingWorker("complete", 0, ScriptedSearch({ false }) { slices[0]++ }),
            PortfolioWorker.ofMinimize("heuristic", 1, countsInstructions = true, resumable = { heuristic }) {
                    _,
                    _,
                    _,
                    _,
                ->
                error("the retained handle must resume")
            },
        )

        val result = Portfolio.thompson(workers, seed = 3L).use {
            it.minimize(ExecutionControl { slices.sum() >= 200 })
        }

        assertIs<MinimizeResult.Unknown>(result)
        assertTrue(slices[0] > 2 * slices[1], "complete search ran ${slices[0]} of ${slices.sum()} slices")
        assertTrue(result.stats.portfolio.arms[1].credit.getValue("Violation") > 0.0)
        assertFalse(result.stats.portfolio.arms[1].credit.containsKey("FirstSolution"))
    }

    @Test
    fun `lower violation after an incumbent should cede time to complete search`() {
        val slices = IntArray(2)
        val source = ScriptedSearch({ false }) { slices[1]++ }
        val heuristic = object : ResumableSearch by source {
            override val stats: SolveStats
                get() = SolveStats(
                    ls = LocalSearchStats(
                        moves = SumResult(slices[1] * 10.0),
                        incumbentViolation = 100.0 / (slices[1] + 1),
                    ),
                )
        }
        val workers = listOf(
            trackingWorker("complete", 0, ScriptedSearch({ it == 0 }) { slices[0]++ })
                .also { it.restartingSearch = true },
            PortfolioWorker.ofMinimize("heuristic", 1, countsInstructions = true, resumable = { heuristic }) {
                    _,
                    _,
                    _,
                    _,
                ->
                error("the retained handle must resume")
            },
        )

        val result = Portfolio.thompson(workers, seed = 3L).also { it.runTimeSource = TestTimeSource() }.use {
            it.minimize(ExecutionControl { slices.sum() >= 200 })
        }

        assertIs<MinimizeResult.BestFound>(result)
        assertTrue(slices[0] > 2 * slices[1], "complete search ran ${slices[0]} of ${slices.sum()} slices")
    }

    @Test
    fun `local search objective improvements should still earn share during the improvement phase`() {
        val slices = IntArray(2)
        val source = ScriptedSearch({ it > 0 }, start = 500.0) { slices[1]++ }
        val heuristic = object : ResumableSearch by source {
            override val stats: SolveStats
                get() = SolveStats(
                    ls = LocalSearchStats(
                        moves = SumResult(slices[1] * 10.0),
                        incumbentViolation = 100.0 / (slices[1] + 1),
                    ),
                )
        }
        val workers = listOf(
            trackingWorker("complete", 0, ScriptedSearch({ it == 0 }, start = 1_000.0) { slices[0]++ })
                .also { it.restartingSearch = true },
            PortfolioWorker.ofMinimize("heuristic", 1, countsInstructions = true, resumable = { heuristic }) {
                    _,
                    _,
                    _,
                    _,
                ->
                error("the retained handle must resume")
            },
        )

        val result = Portfolio.thompson(workers, seed = 3L).also { it.runTimeSource = TestTimeSource() }.use {
            it.minimize(ExecutionControl { slices.sum() >= 200 })
        }

        assertTrue(assertIs<MinimizeResult.BestFound>(result).objectiveValue < 500.0)
        assertTrue(slices[1] > 2 * slices[0], "local search ran ${slices[1]} of ${slices.sum()} slices")
    }

    @Test
    fun `cancelled heuristic initialization should preserve feasibility feedback regardless of charged work`() {
        val schedules = listOf(0L, 17L).map { initialWork ->
            val visits = ArrayList<Int>()
            var moves = 0
            val source = ScriptedSearch({ false }) {
                visits += 1
                moves++
            }
            val heuristic = object : ResumableSearch by source {
                override val stats: SolveStats
                    get() = SolveStats(ls = LocalSearchStats(moves = SumResult(moves * 10.0)))
            }
            val workers = listOf(
                trackingWorker("complete", 0, ScriptedSearch({ false }) { visits += 0 }),
                PortfolioWorker.ofMinimize("heuristic", 1, countsInstructions = true, resumable = { heuristic }) {
                        _,
                        _,
                        _,
                        _,
                    ->
                    error("the retained handle must resume")
                },
                PortfolioWorker.ofMinimize("opening", 2, countsInstructions = true, resumable = {
                    visits += 2
                    throw SearchInitializationCancelled(SolveStats.EMPTY, initialWork)
                }) { _, _, _, _ -> error("cancelled initialization must retire") },
            )
            val bandit = object : UnivariateBandit {
                override val nbrArms = workers.size
                override val random = Random(3)
                override fun choose() = 0
                override fun update(armIndex: Int, value: Double, weight: Double) = Unit
                override fun reset() = Unit
                override fun exportState(): StatState = StateList(emptyList())
                override fun validateState(state: StatState) = Unit
                override fun restoreState(state: StatState) = Unit
            }

            Portfolio(workers, bandit).also { it.runTimeSource = TestTimeSource() }.use {
                it.minimize(ExecutionControl { visits.size >= 200 })
            }
            visits
        }

        assertEquals(schedules.first(), schedules.last())
    }

    @Test
    fun `complete workers should receive elapsed opportunity despite heterogeneous segment costs`() {
        val clock = TestTimeSource()
        val elapsed = LongArray(3)
        val visits = IntArray(3)
        val costs = longArrayOf(10L, 100L, 500L)
        val workers = List(3) { arm ->
            val source = ScriptedSearch({ false }) {
                visits[arm]++
                elapsed[arm] += costs[arm]
                clock += costs[arm].milliseconds
            }
            val handle = object : ResumableSearch by source {
                override val stats: SolveStats
                    get() = if (arm == 2) {
                        SolveStats(
                            ls = LocalSearchStats(
                                moves = SumResult(visits[arm] * 10.0),
                                incumbentViolation = 1.0 / (visits[arm] + 1),
                            ),
                        )
                    } else {
                        SolveStats.EMPTY
                    }
            }
            if (arm == 2) {
                PortfolioWorker.ofMinimize(
                    "heuristic",
                    arm,
                    countsInstructions = true,
                    resumable = { handle },
                ) { _, _, _, _ -> error("the retained handle must resume") }
            } else {
                trackingWorker("arm$arm", arm, handle)
            }
        }

        val result = Portfolio.thompson(workers, seed = 3L).also { it.runTimeSource = clock }.use {
            it.minimize(ExecutionControl { elapsed.sum() >= 6_000L })
        }

        assertIs<MinimizeResult.Unknown>(result)
        val owed = (elapsed.sum() - 2_000L) / 4
        assertTrue(elapsed[0] >= owed - costs.max(), "cheap complete worker received ${elapsed[0]} ms, owed $owed")
        assertTrue(elapsed[1] >= owed - costs.max(), "costly complete worker received ${elapsed[1]} ms, owed $owed")
        assertTrue(visits[0] > visits[1])
        assertTrue(elapsed[2] > 0L)
    }

    @Test
    fun `finished complete workers should leave elapsed coverage to their live siblings`() {
        val clock = TestTimeSource()
        val elapsed = LongArray(3)
        val finished = TrackingResumableSearch(MinimizeResult.Unknown(TerminationReason.BudgetExhausted), onRun = {
            elapsed[0] += 250L
            clock += 250.milliseconds
        })
        val workers = listOf(
            trackingWorker("finished", 0, finished),
            trackingWorker(
                "live",
                1,
                ScriptedSearch({ false }) {
                    elapsed[1] += 10L
                    clock += 10.milliseconds
                },
            ),
            trackingWorker(
                "heuristic",
                2,
                ScriptedSearch({ false }) {
                    elapsed[2] += 500L
                    clock += 500.milliseconds
                },
            ).also { it.family = ArmFamily.LocalSearch },
        )

        Portfolio.thompson(workers, seed = 3L).also { it.runTimeSource = clock }.use {
            it.minimize(ExecutionControl { elapsed.sum() >= 6_000L })
        }

        assertEquals(250L, elapsed[0])
        assertEquals(1, finished.closes)
        assertTrue(elapsed[1] >= (elapsed[1] + elapsed[2] - 2_000L) / 2 - 500L)
        assertTrue(elapsed[2] > 0L)
    }

    @Test
    fun `repeated heuristic preparation should preserve elapsed opportunity for silent complete search`() {
        val clock = TestTimeSource()
        val elapsed = LongArray(2)
        val complete = TrackingResumableSearch(null, onRun = {
            elapsed[0] += 10L
            clock += 10.milliseconds
        })
        val preparing = TrackingResumableSearch(null, onRun = {
            elapsed[1] += 500L
            clock += 500.milliseconds
        }, preparationPending = true)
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
        assertEquals(0L, result.stats.portfolio.arms[0].work)
    }

    @Test
    fun `an accepted incumbent should end feasibility elapsed coverage`() {
        val clock = TestTimeSource()
        val elapsed = LongArray(2)
        val workers = listOf(
            trackingWorker(
                "complete",
                0,
                ScriptedSearch({ false }) {
                    elapsed[0] += 10L
                    clock += 10.milliseconds
                },
            ),
            trackingWorker(
                "improver",
                1,
                ScriptedSearch({ true }) {
                    elapsed[1] += 500L
                    clock += 500.milliseconds
                },
            ).also { it.family = ArmFamily.LocalSearch },
        )
        var checks = 0
        val portfolio = Portfolio.thompson(workers, seed = 3L, witnessCheck = { _, _ ->
            checks++
            null
        }).also { it.runTimeSource = clock }

        val result = portfolio.use { it.minimize(ExecutionControl { elapsed.sum() >= 6_000L }) }

        assertIs<MinimizeResult.BestFound>(result)
        assertTrue(checks > 0)
        assertTrue(elapsed[0] < 500L)
    }

    @Test
    fun `the arm that found the first solution should lose its lead to the arm improving it`() {
        val slices = IntArray(2)
        val finder = ScriptedSearch({ it == 0 }, start = 1_000.0) { slices[0]++ }
        val improver = ScriptedSearch({ it > 0 }, start = 500.0) { slices[1]++ }
        val workers = listOf(trackingWorker("finder", 0, finder), trackingWorker("improver", 1, improver))
        var polls = 0

        Portfolio.thompson(workers, seed = 3L).also { it.runTimeSource = TestTimeSource() }.use {
            it.minimize(ExecutionControl { ++polls > 100 })
        }

        assertTrue(slices[1] > 3 * slices[0], "finder ${slices[0]} slices, improver ${slices[1]}")
    }

    @Test
    fun `the first incumbent should admit improvement variants at their base allowance`() {
        val slices = IntArray(2)
        val workers = listOf(
            trackingWorker("finder", 0, ScriptedSearch({ it == 2 }) { slices[0]++ }),
            trackingWorker("variant", 1, ScriptedSearch({ true }, start = 500.0) { slices[1]++ })
                .also { it.improvementOnly = true },
        )

        val result = Portfolio.thompson(workers, baseSliceWork = 7L).use {
            it.minimize(ExecutionControl { slices[1] >= 1 })
        }

        assertEquals(499.0, assertIs<MinimizeResult.WithSample>(result).objectiveValue)
        assertEquals(7L, result.stats.portfolio.arms[1].work)
        assertEquals(listOf(3, 1), slices.toList())
    }

    @Test
    fun `retiring the first solution pool should admit deferred arms`() {
        val unfinished = TrackingResumableSearch(MinimizeResult.Unknown(TerminationReason.BudgetExhausted))
        val witness = Sample(BooleanArray(0), LongArray(0))
        val deferred = TrackingResumableSearch(MinimizeResult.Optimal(witness, 3.0))
        val workers = listOf(
            trackingWorker("unfinished", 0, unfinished),
            trackingWorker("deferred", 1, deferred).also { it.improvementOnly = true },
        )

        val result = Portfolio.thompson(workers).use { it.minimize() }

        assertEquals(3.0, assertIs<MinimizeResult.Optimal>(result).objectiveValue)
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

            val localShare = slices.drop(1).sum().toDouble() / slices.sum()
            assertTrue(localShare < 0.35, "$locals local search arms took $localShare of the segments")
        }
    }

    @Test
    fun `deferred variants should preserve the first solution family schedule`() {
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

        assertEquals(schedules.first(), schedules[1])
        assertEquals(schedules.first(), schedules[2])
    }

    @Test
    fun `an arm raising the proven floor should take more of the run than one doing nothing`() {
        val slices = IntArray(3)
        val floor = SharedObjectiveBound()
        floor.publish(0.0)
        val pools = SharedPools(clauses = null, cuts = null, bounds = floor)
        val finder = ScriptedSearch({ it == 0 }) { slices[0]++ }
        val raiser = ScriptedSearch({ false }) {
            slices[1]++
            pools.contributions.note(Contribution.Floor, 1, floor.publish(floor.current() + 1.0))
        }
        val idle = ScriptedSearch({ false }) { slices[2]++ }
        val workers = listOf(finder, raiser, idle).mapIndexed { arm, search ->
            trackingWorker("arm$arm", arm, search).also {
                it.sharedPools = pools
                it.sharing = setOf(Contribution.Floor)
            }
        }
        var polls = 0

        Portfolio.thompson(workers).also { it.runTimeSource = TestTimeSource() }.use {
            it.minimize(ExecutionControl { ++polls > 300 })
        }

        assertTrue(slices[1] > 3 * slices[2], "raiser ${slices[1]} slices, idle ${slices[2]}")
    }

    @Test
    fun `an arm whose shared clauses others use should take more of the run than one sharing nothing`() {
        val slices = IntArray(3)
        val pools = SharedPools(clauses = null, cuts = null)
        val finder = ScriptedSearch({ true }) {
            slices[0]++
            pools.contributions.note(Contribution.Clause, origin = 1, amount = 5.0)
        }
        val sharer = ScriptedSearch({ false }) { slices[1]++ }
        val idle = ScriptedSearch({ false }) { slices[2]++ }
        val workers = listOf(finder, sharer, idle).mapIndexed { arm, search ->
            trackingWorker("arm$arm", arm, search).also {
                it.sharedPools = pools
                it.sharing = setOf(Contribution.Clause)
            }
        }
        var polls = 0

        Portfolio.thompson(workers).also { it.runTimeSource = TestTimeSource() }.use {
            it.minimize(ExecutionControl { ++polls > 300 })
        }

        assertTrue(slices[1] > 3 * slices[2], "sharer ${slices[1]} slices, idle ${slices[2]}")
    }

    @Test
    fun `an arm below its owed share should be scheduled before the policy chooses`() {
        val reached = ArrayList<Int>()
        val clock = TickingTimeSource()
        val fallback = clock.markNow() + 10.seconds

        endlessCountedPortfolio(reached, sliceMillis = 20L, minShares = doubleArrayOf(1.0, 0.0), clock = clock).use {
            it.minimize(ExecutionControl { reached.size >= 5 || fallback.hasPassedNow() })
        }

        assertEquals(listOf(0, 1, 0, 0, 0), reached)
    }

    @Test
    fun `bounded satisfaction should owe minimum shares by node charges`() {
        for (peerMillis in listOf(1L, 100L)) {
            val budget = NodeBudget(100)
            val clock = TestTimeSource()
            val reached = ArrayList<Int>()
            val workers = List(2) { arm ->
                val handle = object : ResumableSolve {
                    override val isDone: Boolean get() = false
                    override val stats: SolveStats get() = SolveStats.EMPTY
                    override var work: Long = 0L
                        private set

                    override fun runSlice(
                        global: ExecutionControl, sliceMillis: Long, sliceNodes: Long,
                    ): SolveResult? {
                        reached += arm
                        if (arm == 0) {
                            budget.spend()
                            work += 40L
                            clock += 10.milliseconds
                        } else {
                            budget.spendMoves(8)
                            work += 8L
                            clock += peerMillis.milliseconds
                        }
                        return null
                    }
                }
                PortfolioWorker.ofSolve("worker-$arm", arm, resumable = { handle }) { _, _ ->
                    error("the retained handle must run")
                }
            }

            Portfolio.thompson(workers, minShares = doubleArrayOf(0.75, 0.0)).use {
                it.nodeBudget = budget
                it.runTimeSource = clock
                it.solve(ExecutionControl { reached.size >= 3 })
            }

            assertEquals(listOf(0, 1, 0), reached)
        }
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
                    clock += 1.milliseconds
                })),
            ).onEach { it.restartingSearch = true }
            val bandit = fixedBandit(2, arm = 1)

            Portfolio(workers, bandit, minShares = doubleArrayOf(1.0, 0.0)).also {
                it.runTimeSource = clock
            }.use {
                it.reserveBeforeIncumbentOnly = feasibilityOnly
                it.minimize(ExecutionControl { reached.size >= 3 })
            }

            assertEquals(listOf(0, 1, if (feasibilityOnly) 1 else 0), reached)
        }
    }

    @Test
    fun `incumbent probes should continue only after earning progress`() {
        for (productive in listOf(false, true)) {
            val reached = ArrayList<Int>()
            val probe = ScriptedSearch({ productive && it == 0 }, start = 500.0) { reached += 1 }
            val workers = listOf(
                trackingWorker("finder", 0, ScriptedSearch({ it == 0 }) { reached += 0 }),
                trackingWorker("probe", 1, probe),
            )
            val bandit = fixedBandit(2, arm = 1)

            val result = Portfolio(workers, bandit, maxSliceWork = 5_000L).also {
                it.runTimeSource = TestTimeSource()
            }.use {
                it.incumbentProbeArms = setOf(1)
                it.minimize(ExecutionControl { reached.size >= 15 })
            }

            assertIs<MinimizeResult.BestFound>(result)
            if (productive) {
                assertEquals(listOf(0) + List(14) { 1 }, reached)
            } else {
                assertEquals(60_000L, probe.work)
                assertEquals(listOf(0, 0), reached.takeLast(2))
            }
        }
    }

    @Test
    fun `incumbent probes should retain feasibility work before a witness`() {
        val slices = IntArray(2)
        val workers = listOf(
            trackingWorker("finder", 0, ScriptedSearch({ false }) { slices[0]++ }),
            trackingWorker("probe", 1, ScriptedSearch({ it == 2 }) { slices[1]++ }),
        )

        val result = Portfolio.thompson(workers, minShares = doubleArrayOf(0.0, 1.0)).use {
            it.incumbentProbeArms = setOf(1)
            it.minimize(ExecutionControl { slices.sum() >= 5 })
        }

        assertIs<MinimizeResult.BestFound>(result)
        assertEquals(4, slices[1])
    }

    @Test
    fun `an overshooting slice should not wipe peer bandit history`() {
        val slices = IntArray(3)
        val reliable = object : SlicedSearch() {
            private var nextObjective = 1_000.0
            override var work: Long = 0L
                private set
            override fun advance(slice: Slice): MinimizeResult? {
                if (slices[0]++ < 30) slice.publish(--nextObjective)
                work += 5_000L
                return null
            }
        }
        val idle = object : SlicedSearch() {
            override var work: Long = 0L
                private set
            override fun advance(slice: Slice): MinimizeResult? {
                slices[1]++
                work += 5_000L
                return null
            }
        }
        val overshooting = object : SlicedSearch() {
            override var work: Long = 0L
                private set
            override fun advance(slice: Slice): MinimizeResult? {
                slices[2]++
                if (slices[2] == 1) {
                    work += 5_000L
                    return null
                }
                work += 10_000_000L
                return MinimizeResult.Unknown(TerminationReason.BudgetExhausted)
            }
        }
        val workers = listOf(
            trackingWorker("reliable", 0, reliable).also { it.restartingSearch = true },
            trackingWorker("idle", 1, idle).also { it.restartingSearch = true },
            trackingWorker("overshooting", 2, overshooting).also { it.restartingSearch = true },
        )

        Portfolio.thompson(workers, seed = 7L, baseSliceWork = 5_000L, maxSliceWork = 5_000L, sliceGrowth = 1.0,
            reseedStaleThreshold = 0).also { it.runTimeSource = TestTimeSource() }.use {
            it.minimize(ExecutionControl { slices.sum() >= 140 })
        }

        assertTrue(slices[0] > 3 * slices[1], "reliable=${slices[0]}, idle=${slices[1]}, overshoot=${slices[2]}")
    }

    @Test
    fun `an overshooting slice should not bury the arm under massive failure mass`() {
        val slices = IntArray(2)
        val idle = object : SlicedSearch() {
            override var work: Long = 0L
                private set
            override fun advance(slice: Slice): MinimizeResult? {
                if (slices[0]++ == 0) slice.publish(1_000.0)
                work += 5_000L
                return null
            }
        }
        val recovering = object : SlicedSearch() {
            private var nextObjective = 500.0
            override var work: Long = 0L
                private set
            override fun advance(slice: Slice): MinimizeResult? {
                val index = ++slices[1]
                if (index >= 3) slice.publish(--nextObjective)
                work += if (index == 2) 10_000_000L else 5_000L
                return null
            }
        }
        val workers = listOf(
            trackingWorker("idle", 0, idle).also { it.restartingSearch = true },
            trackingWorker("recovering", 1, recovering).also { it.restartingSearch = true },
        )

        Portfolio.thompson(workers, seed = 11L, baseSliceWork = 5_000L, maxSliceWork = 5_000L, sliceGrowth = 1.0,
            reseedStaleThreshold = 0).also { it.runTimeSource = TestTimeSource() }.use {
            it.minimize(ExecutionControl { slices.sum() >= 50 })
        }

        assertTrue(slices[1] > slices[0], "recovering=${slices[1]}, idle=${slices[0]}")
    }

    @Test
    fun `stagnant local search on a finite csp prior should cede turns to backtrack peers`() {
        val slices = IntArray(5)
        val workers = List(5) { arm ->
            if (arm == 0) {
                val handle = object : ResumableSolve {
                    override val isDone: Boolean get() = false
                    override val stats: SolveStats
                        get() = SolveStats(
                            ls = LocalSearchStats(
                                moves = SumResult(0.0),
                                incumbentViolation = 10.0,
                            ),
                        )
                    override val work: Long get() = 0L
                    override fun runSlice(global: ExecutionControl, sliceMillis: Long, sliceNodes: Long): SolveResult? {
                        slices[0]++
                        return null
                    }
                }
                PortfolioWorker.ofSolve("ls", 0, countsInstructions = true, resumable = { handle }) { _, _ ->
                    error("the retained handle must run")
                }.also { it.family = ArmFamily.LocalSearch }
            } else {
                val handle = object : ResumableSolve {
                    override val isDone: Boolean get() = false
                    override val stats: SolveStats get() = SolveStats.EMPTY
                    override var work: Long = 0L
                        private set
                    override fun runSlice(global: ExecutionControl, sliceMillis: Long, sliceNodes: Long): SolveResult? {
                        slices[arm]++
                        work += 10L
                        return null
                    }
                }
                PortfolioWorker.ofSolve("bt$arm", arm, resumable = { handle }) { _, _ ->
                    error("the retained handle must run")
                }
            }
        }
        val profile = ProblemProfile(ProblemClass.FiniteCp, optimizing = false, wide = false, scheduling = false)

        Portfolio.thompson(workers, seed = 3L, profile = profile, baseSliceWork = 10L, maxSliceWork = 10L,
            sliceGrowth = 1.0).also { it.runTimeSource = TestTimeSource() }.use {
            it.solve(ExecutionControl { slices.sum() >= 200 })
        }

        val localShare = slices[0].toDouble() / slices.sum()
        assertTrue(localShare < 0.30, "stagnant local search took $localShare of ${slices.sum()} slices")
    }

    @Test
    fun `declined lp default arm should retire in satisfaction and leave remaining turns to complete peer`() {
        val slices = IntArray(2)
        val declinedLp = LpStatsSink().also {
            it.observeComponentAdmission("FUNDING", 0, 0L)
            it.observeNodePass()
        }.snapshot()
        val lpHandle = object : ResumableSolve {
            override val isDone: Boolean get() = false
            override val stats: SolveStats get() = SolveStats(lp = declinedLp)
            override var work: Long = 0L
                private set
            override fun runSlice(global: ExecutionControl, sliceMillis: Long, sliceNodes: Long): SolveResult? {
                slices[0]++
                work += 10L
                return null
            }
        }
        val cpHandle = object : ResumableSolve {
            override val isDone: Boolean get() = false
            override val stats: SolveStats get() = SolveStats.EMPTY
            override var work: Long = 0L
                private set
            override fun runSlice(global: ExecutionControl, sliceMillis: Long, sliceNodes: Long): SolveResult? {
                slices[1]++
                work += 10L
                return null
            }
        }
        val workers = listOf(
            PortfolioWorker.ofSolve("bt/lp-default", 0, resumable = { lpHandle }) { _, _ ->
                error("the retained handle must run")
            }.also { it.backtrackArm = BacktrackArm.LpDefault },
            PortfolioWorker.ofSolve("bt/satOptimized", 1, resumable = { cpHandle }) { _, _ ->
                error("the retained handle must run")
            }.also { it.backtrackArm = BacktrackArm.SatOptimized },
        )

        Portfolio.thompson(workers, seed = 3L, baseSliceWork = 10L, maxSliceWork = 10L, sliceGrowth = 1.0)
            .also { it.runTimeSource = TestTimeSource() }.use {
                it.solve(ExecutionControl { slices.sum() >= 10 })
            }

        assertEquals(1, slices[0])
        assertEquals(9, slices[1])
    }
}
