package com.eignex.klause.localsearch

import com.eignex.klause.backtrack.NodeBudget
import com.eignex.klause.boolProblem
import com.eignex.klause.engine.InstructionSlicedSearch
import com.eignex.klause.engine.SliceAllowance
import com.eignex.klause.factor.arithmetic.ArrayMinMax
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.scheduling.Cumulative
import com.eignex.klause.intProblem
import com.eignex.klause.ir.BoolFoldDefinition
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.localsearch.acceptance.AcceptanceRule
import com.eignex.klause.localsearch.movesource.ConfiguredSource
import com.eignex.klause.localsearch.movesource.MoveSource
import com.eignex.klause.localsearch.movesource.MoveSourceId
import com.eignex.klause.localsearch.movesource.ObjectiveSeed
import com.eignex.klause.localsearch.movesource.Phase
import com.eignex.klause.localsearch.movesource.Pool
import com.eignex.klause.localsearch.scoring.MoveScoring
import com.eignex.klause.localsearch.strategy.FeasibleDescent
import com.eignex.klause.localsearch.strategy.SourceDrivenStrategy
import com.eignex.klause.propagation.bake
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.result.SolveResult
import com.eignex.klause.solution.Assignment
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solution.Move
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.util.ExecutionControl
import kotlin.math.abs
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNull
import kotlin.test.assertTrue

class LocalSearchEngineTest {
    @Test
    fun `a work slice can end during clause indexing before publishing the seed`() {
        val clause = Clause(IntArray(8) { Lit.make(it, true) })
        val problem = boolProblem(8, *Array<Factor>(1024) { clause })
        val search = LocalSearchEngine(LocalSearchModel.open(problem))
        val seed = Sample(BooleanArray(8) { true }, longArrayOf())
        val budget = NodeBudget(100L)
        val params = LocalSearchParams(randomSeed = 7L, maxFlips = 1L, initialAssignment = seed, nodeBudget = budget)
        val found = mutableListOf<Sample>()

        search.resumable(LinearObjective(), params).use { handle ->
            assertNull(handle.runSlice(ExecutionControl.workScheduled(), Long.MAX_VALUE, 1L) { found += it.sample })
            assertTrue(found.isEmpty())
            assertTrue(budget.spent > 0L)

            handle.runSlice(ExecutionControl.workScheduled(), Long.MAX_VALUE, -1L) { found += it.sample }
            assertEquals(seed, found.single())
        }
    }

    @Test
    fun `interrupted initial scoring charges work even with a shared projection`() {
        var expired = false
        val clause = Clause(IntArray(16) { Lit.make(it, true) })
        val factor = object : Factor by clause, Invariant {
            override fun initialize(state: LocalSearchState, factorId: Int) {
                if (factorId == 255) expired = true
            }
        }
        val problem = boolProblem(16, *Array<Factor>(512) { factor })
        val search = LocalSearchEngine(LocalSearchModel.open(problem))
        search.projection.get(ExecutionControl.Never)

        search.resumableSolve(LocalSearchParams(randomSeed = 7L, maxFlips = 1L)).use { handle ->
            assertNull(handle.runSlice(ExecutionControl { expired }, Long.MAX_VALUE, -1L))

            assertTrue(handle.auxiliaryWork > 0L)
            assertIs<SolveResult.Sat>(handle.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L))
        }
    }

    @Test
    fun `satisfaction should resume an interrupted pick without a restart instruction`() {
        val problem = Problem(1, 0, emptyArray(), arrayOf<Factor>(Clause(intArrayOf(Lit.make(0, true)))))
        var expired = false
        val search = interruptedPickSearch(problem) { expired = true }
        val params = LocalSearchParams(
            maxFlips = 2L,
            randomSeed = 0L,
            initialAssignment = Sample(booleanArrayOf(false), longArrayOf()),
        )

        search.resumableSolve(params).use { handle ->
            assertNull(handle.runSlice(ExecutionControl { expired }, Long.MAX_VALUE, -1L))
            assertEquals(0.0, handle.stats.ls.moves.sum)
            expired = false

            val result = handle.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L)

            assertTrue(assertIs<SolveResult.Sat>(result).assignment.boolValue(0))
        }
    }

    @Test
    fun `feasible optimization should resume an interrupted pick without a restart instruction`() {
        val problem = Problem(1, 0, emptyArray(), emptyArray())
        val objective = LinearObjective(boolWeights = longArrayOf(1))
        var expired = false
        val search = interruptedPickSearch(problem) { expired = true }
        val params = LocalSearchParams(
            maxFlips = 2L,
            randomSeed = 0L,
            initialAssignment = Sample(booleanArrayOf(true), longArrayOf()),
        )

        search.resumable(objective, params).use { handle ->
            assertNull(handle.runSlice(ExecutionControl { expired }, Long.MAX_VALUE, -1L) {})
            assertEquals(0.0, handle.stats.ls.moves.sum)
            expired = false

            val result = handle.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {}

            assertEquals(0.0, objective.evaluate(assertIs<MinimizeResult.BestFound>(result).sample))
        }
    }

    // The first pick of the search calls `interrupt` and makes no move; every later pick flips the first Boolean.
    private fun interruptedPickSearch(problem: Problem, interrupt: () -> Unit): LocalSearchEngine {
        var picks = 0
        val strategy = SourceDrivenStrategy(
            sources = emptyList(),
            feasibleDescent = FeasibleDescent.SelfOwned,
            perturbation = {
                if (picks++ == 0) {
                    interrupt()
                    null
                } else {
                    Move.BoolFlip(0)
                }
            },
        )
        return LocalSearchEngine(LocalSearchModel.open(problem), strategy = strategy, greedyRepairOnRestart = false)
    }

    @Test
    fun `native objective descent should replace support around maintained unit definitions`() {
        val problem = boolProblem(
            4,
            Clause(intArrayOf(Lit.make(0, false), Lit.make(1, true), Lit.make(2, true))),
            Clause(intArrayOf(Lit.make(0, true), Lit.make(3, true))),
            Clause(intArrayOf(Lit.make(0, false), Lit.make(3, false))),
        )
        val strategy = SourceDrivenStrategy(
            sources = listOf(ConfiguredSource(ObjectiveSeed())),
            feasibleAcceptance = AcceptanceRule.GreedyDescent,
            feasibleDescent = FeasibleDescent.SelfOwned,
        )
        val search = LocalSearchEngine(
            LocalSearchModel.open(problem),
            strategy = strategy,
            greedyRepairOnRestart = false,
            perMoveInvariants = true,
            definitionalSweep = DefinitionalSweep.infer(
                problem,
                boolFolds = listOf(
                    BoolFoldDefinition(3, intArrayOf(Lit.make(0, false)), true),
                ),
            ),
        )
        val objective = LinearObjective(boolWeights = longArrayOf(0, 5, 1, 100))
        val params = LocalSearchParams(
            maxFlips = 2L,
            randomSeed = 0L,
            initialAssignment = Sample(booleanArrayOf(false, false, false, true), longArrayOf()),
        )

        val result = search.improvements(objective, params, warm = null)
            .filterIsInstance<MinimizeResult.WithSample>().last()

        assertEquals(1.0, objective.evaluate(result.sample))
    }

    @Test
    fun `self owned descent should follow feasibility first objectives`() {
        val problem = Problem(1, 0, emptyArray(), emptyArray())
        val objective = LinearObjective(boolWeights = longArrayOf(1))
        val strategy = SourceDrivenStrategy(
            sources = listOf(ConfiguredSource(ObjectiveSeed())),
            scoring = MoveScoring.Break,
            acceptance = AcceptanceRule.GreedyDescent,
            feasibleDescent = FeasibleDescent.SelfOwned,
        )
        val search = LocalSearchEngine(
            LocalSearchModel.open(problem),
            strategy = strategy,
            restartPolicy = AdaptivePerturbationRestart(perturbationStrength = 0),
        )
        val params = LocalSearchParams(
            maxFlips = 2L,
            randomSeed = 0L,
            initialAssignment = Sample(booleanArrayOf(true), longArrayOf()),
        )

        val result = search.improvements(objective, params, warm = null)
            .filterIsInstance<MinimizeResult.WithSample>().last()

        assertEquals(0.0, objective.evaluate(result.sample))
    }

    @Test
    fun `optimization seed cost observations should follow definition reconciliation`() {
        val observed = mutableListOf<Long>()
        val search = reconcilingSearch(observed)
        val params = LocalSearchParams(
            randomSeed = 0L,
            maxFlips = 1L,
            initialAssignment = Sample(booleanArrayOf(true, true), longArrayOf()),
        )

        search.improvements(LinearObjective(boolWeights = longArrayOf(1, 0)), params, warm = null).toList()

        assertEquals(listOf(2L), observed)
    }

    @Test
    fun `restart cost observations should follow definition reconciliation`() {
        val observed = mutableListOf<Long>()
        val policy = object : RestartPolicy {
            override fun shouldRestart(stepsSinceLastRestart: Int): Boolean = false
            override fun restart(state: LocalSearchState, bestSoFar: Sample?) {
                state.assignment.setBool(0, true)
                state.assignment.setBool(1, true)
                state.recompute()
            }
        }
        val search = reconcilingSearch(observed, policy)

        search.samples(LocalSearchParams(randomSeed = 0L, maxFlips = 1L), warm = null).toList()

        assertEquals(listOf(2L), observed)
    }

    // The search defines the second Boolean as the complement of the first and records the cost at each
    // pick. Both at true violate one clause, and reconciling the definition from there violates two.
    private fun reconcilingSearch(
        observed: MutableList<Long>,
        restartPolicy: RestartPolicy = FixedCadenceRestart(),
    ): LocalSearchEngine {
        val problem = boolProblem(
            2,
            Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true))),
            Clause(intArrayOf(Lit.make(0, false), Lit.make(1, false))),
            Clause(intArrayOf(Lit.make(0, true))),
            Clause(intArrayOf(Lit.make(0, true))),
            Clause(intArrayOf(Lit.make(1, true))),
            Clause(intArrayOf(Lit.make(1, true))),
        )
        val strategy = SourceDrivenStrategy(
            sources = emptyList(),
            perturbation = {
                observed += it.cost
                null
            },
            feasibleDescent = FeasibleDescent.SelfOwned,
        )
        return LocalSearchEngine(
            LocalSearchModel.open(problem),
            strategy = strategy,
            restartPolicy = restartPolicy,
            greedyRepairOnRestart = false,
            perMoveInvariants = true,
            definitionalSweep = DefinitionalSweep.infer(
                problem,
                boolFolds = listOf(
                    BoolFoldDefinition(1, intArrayOf(Lit.make(0, false)), true),
                ),
            ),
        )
    }

    @Test
    fun `suspended definition evaluation should retain completed outputs`() {
        val assignment = Assignment(1, 513)
        assignment.setBool(0, true)
        val domains = Array(513) { IntDomain(0, 1) }
        val sweep = DefinitionalSweep(List(513) { LiteralIntDefinition(it, Lit.make(0, true)) })
        val steps = sweep.pinnedSteps(assignment, domains, emptyArray(), Assumptions.None).iterator()
        steps.next()
        steps.next()
        steps.next()
        assertEquals(1L, assignment.intValue(255))
        assertEquals(0L, assignment.intValue(256))

        assignment.setBool(0, false)
        while (steps.hasNext()) steps.next()

        assertTrue((0..255).all { assignment.intValue(it) == 1L })
        assertTrue((256..512).all { assignment.intValue(it) == 0L })
    }

    @Test
    fun `lifetime cancellation should bound suspended initial preparation`() {
        val problem = Problem(1, 513, Array(513) { IntDomain(0, 9) }, emptyArray())
        val search = LocalSearchEngine(LocalSearchModel.open(problem), greedyRepairOnRestart = false)
        var expired = false
        val params = LocalSearchParams(randomSeed = 7L).withLifetimeCancellation(ExecutionControl { expired })
        val warm = WarmState()
        search.resumableSolve(params, warm).use { handle ->
            var polls = 0
            assertNull(handle.runSlice(ExecutionControl { ++polls >= 12 }, Long.MAX_VALUE, -1L))
            expired = true

            assertNull(handle.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L))

            assertTrue(warm.activityTouches().isEmpty())
            assertFalse(handle.isDone)
        }
        search.resumableSolve(LocalSearchParams(randomSeed = 7L)).use {
            assertIs<SolveResult.Sat>(it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L))
        }
    }

    @Test
    fun `initial preparation pauses should preserve seeded walks and charge only committed instructions`() {
        val problem = intProblem(
            Array(65) { IntDomain(0, 9) },
            Product(0, 1, 2),
            Linear(intArrayOf(1), intArrayOf(0), LinearOp.GE, 10),
            numBoolVars = 65,
        )
        for (seeded in listOf(false, true)) {
            val traces = listOf(0, 8, 32).map { stopAt ->
                val trace = mutableListOf<Pair<Sample, Long>>()
                val search = LocalSearchEngine(
                    LocalSearchModel.open(problem),
                    strategy = tracedWalk(trace),
                    greedyRepairOnRestart = false,
                    definitionalSweep = DefinitionalSweep.infer(problem),
                    perMoveInvariants = true,
                    seedImplicitOnRestart = true,
                )
                val budget = NodeBudget(10L)
                val warm = WarmState().also {
                    it.factorWeights = doubleArrayOf(3.0, 4.0)
                    it.activityTouches = IntArray(130) { 2 }
                }
                val params = LocalSearchParams(
                    maxFlips = 4L,
                    randomSeed = 7L,
                    nodeBudget = budget,
                    assumptions = Assumptions(bools = mapOf(64 to true), ints = mapOf(1 to 1L)),
                    initialAssignment = if (seeded) Sample(BooleanArray(65), LongArray(65) { 1L }) else null,
                )
                search.resumableSolve(params, warm).use { handle ->
                    if (stopAt != 0) {
                        var polls = 0
                        assertNull(handle.runSlice(ExecutionControl { ++polls >= stopAt }, Long.MAX_VALUE, -1L))
                        assertTrue(trace.isEmpty())
                    }
                    handle.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L)
                }
                trace to budget.movesLeft()
            }
            assertTrue(traces.first().first.isNotEmpty())
            assertTrue(traces.all { it == traces.first() })
        }
    }

    @Test
    fun `closing suspended initialization should leave warm state private and permit reopening`() {
        val problem = intProblem(
            Array(513) { IntDomain(0, 9) },
            Linear(intArrayOf(1), intArrayOf(0), LinearOp.GE, 10),
            numBoolVars = 1,
        )
        val params = LocalSearchParams(maxFlips = 1L, randomSeed = 3L)
        for (stopAt in listOf(1, 70)) {
            val search = LocalSearchEngine(LocalSearchModel.open(problem), greedyRepairOnRestart = false)
            val warm = WarmState()
            var polls = 0
            val handle = search.resumableSolve(params, warm)
            assertNull(handle.runSlice(ExecutionControl { ++polls >= stopAt }, Long.MAX_VALUE, -1L))
            handle.close()
            handle.close()
            assertTrue(warm.activityTouches().isEmpty())
            assertFailsWith<IllegalStateException> { handle.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) }
            search.resumableSolve(params, warm).use {
                assertIs<SolveResult.Unknown>(it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L))
            }
            assertTrue(warm.activityTouches().isNotEmpty())
        }
    }

    @Test
    fun `satisfaction should resume after projection preparation expires`() {
        var expired = false
        val factors = Array<Factor>(512) { fid ->
            val clause = Clause(intArrayOf(Lit.make(0, true), Lit.make(0, false)))
            object : Factor by clause, Invariant {
                override val boolVars: IntArray
                    get() {
                        if (fid == 255) expired = true
                        return clause.boolVars
                    }
            }
        }
        val problem = Problem(1, 0, emptyArray(), factors + Clause(intArrayOf(Lit.make(0, true))))
        expired = false
        val search = LocalSearchEngine(LocalSearchModel.open(problem), greedyRepairOnRestart = false)
        val warm = WarmState()
        val params = LocalSearchParams(
            randomSeed = 0L,
            maxFlips = 2L, initialAssignment = Sample(booleanArrayOf(true), LongArray(0)),
        )

        search.resumableSolve(params, warm).use { handle ->
            assertNull(handle.runSlice(ExecutionControl { expired }, Long.MAX_VALUE, -1L))
            assertTrue(warm.activityTouches().isEmpty())

            val result = assertIs<SolveResult.Sat>(handle.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L))

            assertTrue(result.assignment.bools[0])
        }
    }

    private fun countedTautologies(initialized: IntArray, onHalf: () -> Unit) = Array<Factor>(initialized.size) { _ ->
        val clause = Clause(intArrayOf(Lit.make(0, true), Lit.make(0, false)))
        object : Factor by clause, Invariant {
            override fun initialize(state: LocalSearchState, factorId: Int) {
                initialized[factorId]++
                if (factorId == 255) onHalf()
            }
        }
    }

    @Test
    fun `satisfaction should resume initial scoring without repeating completed factors`() {
        var expired = false
        val initialized = IntArray(512)
        val factors = countedTautologies(initialized) { expired = true }
        val problem = Problem(1, 0, emptyArray(), factors + Clause(intArrayOf(Lit.make(0, true))))
        val search = LocalSearchEngine(LocalSearchModel.open(problem), greedyRepairOnRestart = false)
        val warm = WarmState()
        val params = LocalSearchParams(
            randomSeed = 0L,
            maxFlips = 2L, initialAssignment = Sample(booleanArrayOf(false), LongArray(0)),
        )

        search.resumableSolve(params, warm).use { handle ->
            assertNull(handle.runSlice(ExecutionControl { expired }, Long.MAX_VALUE, -1L))
            assertTrue(initialized.any { it == 0 })
            assertTrue(warm.activityTouches().isEmpty())
            expired = false

            val result = assertIs<SolveResult.Sat>(handle.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L))

            assertTrue(result.assignment.bools[0])
            assertTrue(initialized.all { it == 1 })
        }
    }

    @Test
    fun `optimization should not publish a partially scored assignment`() {
        var expired = false
        val initialized = IntArray(512)
        val factors = countedTautologies(initialized) { expired = true }
        val problem = Problem(
            1,
            0,
            emptyArray(),
            factors + arrayOf<Factor>(Clause(intArrayOf(Lit.make(0, true))), Clause(intArrayOf(Lit.make(0, false)))),
        )
        val search = LocalSearchEngine(LocalSearchModel.open(problem), greedyRepairOnRestart = false)
        val found = mutableListOf<Sample>()

        search.resumable(
            LinearObjective(boolWeights = longArrayOf(1)),
            LocalSearchParams(randomSeed = 0L, maxFlips = 1L),
        ).use { handle ->
            assertNull(handle.runSlice(ExecutionControl { expired }, Long.MAX_VALUE, -1L) { found += it.sample })
            assertTrue(initialized.any { it == 0 })
            assertTrue(found.isEmpty())
            expired = false

            assertIs<MinimizeResult.Unknown>(
                handle.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) { found += it.sample },
            )

            assertTrue(found.isEmpty())
        }
    }

    @Test
    fun `optimization should complete initial greedy repair after a cancelled slice`() {
        val problem = boolProblem(32, *Array<Factor>(32) { Clause(intArrayOf(Lit.make(it, true))) })
        val search = LocalSearchEngine(LocalSearchModel.open(problem))
        val found = mutableListOf<Sample>()
        var polls = 0

        search.resumable(
            LinearObjective(boolWeights = LongArray(32) { 1L }),
            LocalSearchParams(maxFlips = 1L, randomSeed = 3L),
        ).use { handle ->
            assertNull(handle.runSlice(ExecutionControl { ++polls >= 3 }, Long.MAX_VALUE, -1L) { found += it.sample })
            assertTrue(found.isEmpty())

            val result = handle.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) { found += it.sample }

            assertIs<MinimizeResult.BestFound>(result)
            assertTrue(found.single().bools.all { it })
        }
    }

    @Test
    fun `local search should run a nonlinear factor over wide domains`() {
        val wide = IntDomain(0, 1L shl 40)
        val maxOf = ArrayMinMax(result = 0, xs = intArrayOf(1, 2), max = true)
        val model = Problem(0, 3, Array(3) { wide }, arrayOf<Factor>(maxOf))

        assertTrue(localSearchSupports(LocalSearchModel.of(model.bake())))
    }

    private fun wideSchedule(): Problem = intProblem(
        Cumulative(intArrayOf(0, 1), longArrayOf(2, 2), longArrayOf(1, 1), capacity = 1),
        *Array(2) { IntDomain(0, 1L shl 40) },
    )

    @Test
    fun `a schedule over wide domains should be searched`() {
        val result = LocalSearchSolver(wideSchedule().bake()).solve(LocalSearchParams(maxFlips = 1_000, randomSeed = 1))

        val starts = assertIs<SolveResult.Sat>(result).assignment.ints
        assertTrue(abs(starts[0] - starts[1]) >= 2, "starts=${starts.toList()}")
    }

    @Test
    fun `a resumed local search should retain its bound lifetime cancellation scope`() {
        val problem = intProblem(Linear(intArrayOf(1), intArrayOf(0), LinearOp.GE, 10), IntDomain(0, 3))
        val search = LocalSearchEngine(LocalSearchModel.open(problem), greedyRepairOnRestart = false)
        var cancelled = false
        val params = LocalSearchParams(
            maxFlips = 10L,
            randomSeed = 3L,
            initialAssignment = Sample(BooleanArray(0), longArrayOf(0)),
        ).withLifetimeCancellation(ExecutionControl { cancelled })

        search.resumable(LinearObjective(intCoefficients = longArrayOf(1)), params).use { handle ->
            val counted = assertIs<InstructionSlicedSearch>(handle)
            assertNull(counted.runSlice(SliceAllowance(ExecutionControl.Never, Long.MAX_VALUE, instructions = 1L)) {})
            cancelled = true

            assertNull(handle.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {})

            assertFalse(handle.isDone)
        }
    }

    @Test
    fun `self owned feasible walk should revert feasibility breaking compound moves without snapshot corruption`() {
        val problem = intProblem(
            Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.EQ, 4),
            IntDomain(0, 4),
            IntDomain(0, 4),
        )
        var picked = false
        val badCompoundSource = object : MoveSource {
            override val id = MoveSourceId("test-bad-compound")
            override val phase = Phase.Feasible
            override val pool = Pool.NoiseEligible
            override fun generate(state: LocalSearchState, sink: MoveSink) {
                if (!picked) {
                    picked = true
                    sink.addCompound(listOf(Move.IntSet(0, 0L), Move.IntSet(1, 0L)))
                } else {
                    sink.addCompound(listOf(Move.IntSet(0, 1L), Move.IntSet(1, 3L)))
                }
            }
        }
        val strategy = SourceDrivenStrategy(
            sources = listOf(ConfiguredSource(badCompoundSource)),
            acceptance = AcceptanceRule.Greedy,
            feasibleDescent = FeasibleDescent.SelfOwned,
        )
        val search = LocalSearchEngine(
            LocalSearchModel.open(problem),
            strategy = strategy,
            greedyRepairOnRestart = false,
        )
        val objective = LinearObjective(intCoefficients = longArrayOf(2L, 1L))
        val params = LocalSearchParams(
            maxFlips = 4L,
            randomSeed = 0L,
            initialAssignment = Sample(BooleanArray(0), longArrayOf(2L, 2L)),
        )

        val best = search.improvements(objective, params, warm = null)
            .filterIsInstance<MinimizeResult.WithSample>().last()

        assertEquals(4L, best.sample.ints[0] + best.sample.ints[1])
        assertEquals(5.0, objective.evaluate(best.sample))
    }
}
