package com.eignex.klause.meta.alns

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.engine.InstructionSlicedSearch
import com.eignex.klause.engine.Optimizer
import com.eignex.klause.engine.SliceAllowance
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Cardinality
import com.eignex.klause.factor.scheduling.Diffn
import com.eignex.klause.ir.BoolFoldDefinition
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.localsearch.DefinitionalSweep
import com.eignex.klause.localsearch.LocalSearchParams
import com.eignex.klause.localsearch.LocalSearchSolver
import com.eignex.klause.lp.bounding.LpBacktrackConfig
import com.eignex.klause.lp.bounding.LpConfig
import com.eignex.klause.meta.alns.AlnsTestFixtures.NoFeasibleLs
import com.eignex.klause.meta.alns.AlnsTestFixtures.SELECT_WEIGHTS
import com.eignex.klause.meta.alns.AlnsTestFixtures.bootstrapAt
import com.eignex.klause.meta.alns.AlnsTestFixtures.chainProblem
import com.eignex.klause.meta.alns.AlnsTestFixtures.chainSweep
import com.eignex.klause.meta.alns.AlnsTestFixtures.opening
import com.eignex.klause.meta.alns.AlnsTestFixtures.selectObjective
import com.eignex.klause.meta.alns.AlnsTestFixtures.selectOptimum
import com.eignex.klause.meta.alns.AlnsTestFixtures.selectProblem
import com.eignex.klause.portfolio.TrackingResumableSearch
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.propagation.bake
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.incumbent.IncumbentExchange
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.objective.Objective
import com.eignex.klause.solver.resources.NodeBudget
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.random.Random
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class AlnsTest {
    @Test
    fun `connected rectangle repair should reopen a coupled source choice`() {
        val problem = connectedRectanglesProblem()
        val objective = LinearObjective(intCoefficients = longArrayOf(0, 1, 0, 0, 0, 0, 0, 0, 0))
        val center = Sample(booleanArrayOf(false), longArrayOf(0, 4, 0, 0, 2, 2, 7, 0, 2))
        val alns = Alns(inner = NoFeasibleLs(problem), repairOperators = listOf(RepairOperator { null }),
            backtrack = BacktrackSolver(problem), backtrackParams = BacktrackParams(randomSeed = 7L),
            maxIterations = 1, connectedRepairRelaxation = LpBacktrackConfig(lpConfig = LpConfig.AUTO))

        var incumbent = center
        alns.resumable(objective, LocalSearchParams(randomSeed = 0L, initialAssignment = center)).use { search ->
            search.runSlice(ExecutionControl.Never, Long.MAX_VALUE, 32_000L) { incumbent = it.sample }
        }

        assertEquals(2L, incumbent.intValue(1))
        assertTrue(incumbent.boolValue(0))
    }

    @Test
    fun `a fresh connected scope should get the ordinary improvement in the same slice`() {
        val problem = connectedRectanglesProblem()
        val objective = LinearObjective(intCoefficients = longArrayOf(0, 1))
        val seed = Sample(booleanArrayOf(false), longArrayOf(0, 4, 0, 0, 2, 2, 7, 0, 2))
        val ordinary = Sample(booleanArrayOf(false), longArrayOf(0, 3, 0, 0, 2, 2, 7, 0, 2))
        var repairs = 0
        var followingCenter: Long? = null
        val alns = Alns(inner = NoFeasibleLs(problem),
            destroyOperators = listOf(
                DestroyOperator { FreedVars(intArrayOf(0), intArrayOf(1)) },
            ),
            repairOperators = listOf(RepairOperator { context ->
                when (++repairs) {
                    2 -> ordinary
                    3 -> {
                        followingCenter = context.incumbent.intValue(1)
                        null
                    }
                    else -> null
                }
            }),
            backtrack = BacktrackSolver(problem), backtrackParams = BacktrackParams(randomSeed = 7L),
            maxIterations = 3, flipsPerIteration = 4L,
            connectedRepairRelaxation = LpBacktrackConfig(lpConfig = LpConfig.AUTO))
        val handle = assertIs<InstructionSlicedSearch>(
            alns.resumable(objective, LocalSearchParams(randomSeed = 0L, initialAssignment = seed)),
        )
        val published = mutableListOf<Long>()

        handle.use { search ->
            search.runSlice(SliceAllowance(ExecutionControl.Never, Long.MAX_VALUE, instructions = 4L)) {}
            search.runSlice(SliceAllowance(ExecutionControl.Never, Long.MAX_VALUE, instructions = 32_000L)) {
                published.add(it.sample.intValue(1))
            }
        }

        assertEquals(listOf(3L, 2L), published)
        assertEquals(2L, followingCenter)
    }

    @Test
    fun `connected repair should run first when its offer could exhaust the shared work`() {
        val problem = connectedRectanglesProblem()
        val objective = LinearObjective(intCoefficients = longArrayOf(0, 1))
        val seed = Sample(booleanArrayOf(false), longArrayOf(0, 4, 0, 0, 2, 2, 7, 0, 2))
        val budget = NodeBudget(2_000L)
        val alns = Alns(inner = NoFeasibleLs(problem),
            destroyOperators = listOf(
                DestroyOperator { FreedVars(intArrayOf(0), intArrayOf(1)) },
            ),
            repairOperators = listOf(RepairOperator { null }), backtrack = BacktrackSolver(problem),
            backtrackParams = BacktrackParams(randomSeed = 7L, nodeBudget = budget),
            maxIterations = 2, flipsPerIteration = 32_000L,
            connectedRepairRelaxation = LpBacktrackConfig(lpConfig = LpConfig.AUTO))
        val handle = assertIs<InstructionSlicedSearch>(
            alns.resumable(objective, LocalSearchParams(
                randomSeed = 0L,
                initialAssignment = seed, nodeBudget = budget,
            )),
        )
        var incumbent = seed

        handle.use { search ->
            search.runSlice(SliceAllowance(ExecutionControl.Never, Long.MAX_VALUE, instructions = 4L)) {}
            search.runSlice(
                SliceAllowance(ExecutionControl.Never, Long.MAX_VALUE, instructions = 32_000L),
            ) { incumbent = it.sample }
        }

        assertEquals(2L, incumbent.intValue(1))
    }

    private fun connectedRectanglesProblem(): BakedProblem {
        val rectangles = Diffn(
            intArrayOf(0, 1), intArrayOf(2, 3), longArrayOf(), longArrayOf(1, 1),
            widthVars = intArrayOf(4, 5),
        )
        val shared = Diffn(
            intArrayOf(1, 6), intArrayOf(3, 7), longArrayOf(), longArrayOf(1, 1),
            widthVars = intArrayOf(5, 8),
        )
        val border = Linear.reified(Lit.make(0, true), longArrayOf(1), intArrayOf(1), LinearOp.LE, 2L)
        return Problem(1, 9, arrayOf(
            IntDomain(0, 0), IntDomain(2, 5), IntDomain(0, 0), IntDomain(0, 0),
            IntDomain(2, 2), IntDomain(2, 2), IntDomain(7, 7), IntDomain(0, 0), IntDomain(2, 2),
        ), listOf(rectangles, shared, border)).bake()
    }

    @Test
    fun `a worse repair should leave the next neighborhood centered on the best solution`() {
        val problem = selectProblem()
        val best = selectOptimum()
        val worse = Sample(BooleanArray(SELECT_WEIGHTS.size) { true }, LongArray(0))
        val centers = mutableListOf<Pair<Sample, Double>>()
        val alns = Alns(inner = bootstrapAt(problem, best),
            destroyOperators = listOf(DestroyOperator.Random),
            repairOperators = listOf(
                RepairOperator {
                    centers.add(it.incumbent to it.bestObjective)
                    worse
                },
            ),
            minDestroyFraction = 1.0, maxDestroyFraction = 1.0,
            maxIterations = 2, flipsPerIteration = 1)

        alns.minimize(selectObjective, LocalSearchParams(initialAssignment = best, randomSeed = 7))

        assertEquals(List(2) { best to selectObjective.evaluate(best) }, centers)
    }

    @Test
    fun `adoption close failures should release all children and solver ownership exactly once`() {
        val problem = selectProblem()
        val exchange = IncumbentExchange.minimizing<Sample>()
        val cp = TrackingResumableSearch(null, closeFailure = "CP close")
        val ls = TrackingResumableSearch(null)
        val backtrack = BacktrackSolver(problem).opening(cp)
        val inner = NoFeasibleLs(problem).opening(ls)
        val alns = Alns(inner, backtrack = backtrack, pooledIncumbents = exchange, maxIterations = 0)
        val handle = alns.resumable(selectObjective, LocalSearchParams(randomSeed = 0L))
        assertNull(handle.runSlice(ExecutionControl.Never, Long.MAX_VALUE) {})
        val seed = selectOptimum()
        exchange.offer(seed, selectObjective.evaluate(seed))

        assertFailsWith<IllegalStateException> { handle.runSlice(ExecutionControl.Never, Long.MAX_VALUE) {} }
        handle.close()
        alns.resumable(selectObjective, LocalSearchParams(randomSeed = 0L)).close()

        assertEquals(1, cp.closes)
        assertEquals(1, ls.closes)
    }

    @Test
    fun `cancelled literal scope expansion should consume its charged iteration once`() {
        val problem = Problem(301, 0, emptyArray(), emptyArray()).bake()
        val sweep = assertNotNull(
            DefinitionalSweep.infer(
                problem,
                boolFolds = (0 until 300).map {
                    BoolFoldDefinition(it + 1, intArrayOf(Lit.make(it, true)), true)
                },
            ),
        )
        val initial = Sample(BooleanArray(301), LongArray(0))
        val objective = LinearObjective(boolWeights = LongArray(301) { if (it == 0) 1 else 0 })
        var expanding = false
        var polls = 0
        var destroys = 0
        var repairs = 0
        val alns = Alns(
            inner = bootstrapAt(problem, initial),
            destroyOperators = listOf(
                DestroyOperator {
                    destroys++
                    expanding = true
                    FreedVars(intArrayOf(0), intArrayOf())
                },
            ),
            repairOperators = listOf(
                RepairOperator { context ->
                    repairs++
                    context.incumbent
                },
            ),
            maxIterations = 1,
            flipsPerIteration = 8,
            literalSweep = sweep,
        )

        alns.resumable(objective, LocalSearchParams(randomSeed = 0L)).use { handle ->
            val first = handle.runSlice(ExecutionControl { expanding && ++polls >= 2 }, Long.MAX_VALUE) {}
            assertNotNull(first ?: handle.runSlice(ExecutionControl.Never, Long.MAX_VALUE) {})

            assertEquals(1, destroys)
            assertEquals(0, repairs)
        }
    }

    @Test
    fun `unit literal neighborhoods should release source and nested output aliases together`() {
        val problem = chainProblem()
        val sweep = chainSweep(problem)
        val initial = Sample(booleanArrayOf(false, true, false), LongArray(0))
        val objective = LinearObjective(boolWeights = longArrayOf(0, 3, 0))
        for (destroyed in 0..2) {
            val alns = Alns(
                inner = bootstrapAt(problem, initial),
                destroyOperators = listOf(
                    DestroyOperator {
                        FreedVars(intArrayOf(destroyed), intArrayOf())
                    },
                ),
                repairOperators = listOf(
                    RepairOperator { context ->
                        BacktrackRepair(maxDecisions = 8).repair(
                            context.copy(
                                backtrack = BacktrackSolver(problem),
                                backtrackParams = BacktrackParams(randomSeed = 3L),
                            ),
                        )
                    },
                ),
                maxIterations = 1,
                literalSweep = sweep,
            )

            val result = alns.minimize(objective, LocalSearchParams(randomSeed = 3L))

            assertEquals(0.0, objective.evaluate(assertNotNull(result.assignment)), "destroyed=$destroyed")
        }
    }

    @Test
    fun `unit literal neighborhoods should preserve caller pins`() {
        val problem = chainProblem()
        val sweep = chainSweep(problem)
        val initial = Sample(booleanArrayOf(false, true, false), LongArray(0))
        val objective = LinearObjective(boolWeights = longArrayOf(0, 3, 0))
        for (pinned in 0..2) {
            var repairs = 0
            val alns = Alns(
                inner = bootstrapAt(problem, initial),
                destroyOperators = listOf(
                    DestroyOperator {
                        FreedVars(intArrayOf((pinned + 1) % 3), intArrayOf())
                    },
                ),
                repairOperators = listOf(
                    RepairOperator { context ->
                        repairs++
                        assertFalse(pinned in context.freed.bools)
                        assertEquals(initial.boolValue(pinned), context.pinAssumptions.boolValueOrNull(pinned))
                        BacktrackRepair(maxDecisions = 8).repair(
                            context.copy(
                                backtrack = BacktrackSolver(problem),
                                backtrackParams = BacktrackParams(randomSeed = 3L),
                            ),
                        )
                    },
                ),
                maxIterations = 1,
                literalSweep = sweep,
            )
            val params = LocalSearchParams(
                randomSeed = 3L,
                assumptions = Assumptions(bools = mapOf(pinned to initial.boolValue(pinned))),
            )

            val result = alns.minimize(objective, params)

            assertEquals(3.0, objective.evaluate(assertNotNull(result.assignment)), "pinned=$pinned")
            assertEquals(1, repairs)
        }
    }

    @Test
    fun `backtrack repair should stop at the run cancellation on both the reused and the fresh solve path`() {
        val factor = Cardinality.exactlyOne(IntArray(4) { Lit.make(it, true) })
        val problem = Problem(4, 0, emptyArray(), listOf(factor)).bake()
        val objective = LinearObjective(boolWeights = longArrayOf(10L, 5L, 8L, 3L))
        val solver = BacktrackSolver(problem)
        for (reused in listOf(true, false)) {
            for (cancelled in listOf(false, true)) {
                solver.openRepair(objective, BacktrackParams(randomSeed = 0L)).use { handle ->
                    val context = RepairContext(
                        inner = LocalSearchSolver(problem),
                        params = LocalSearchParams(randomSeed = 0L, cancellation = ExecutionControl { cancelled }),
                        objective = objective,
                        pinAssumptions = Assumptions.None,
                        incumbent = Sample(booleanArrayOf(true, false, false, false), LongArray(0)),
                        freed = FreedVars(intArrayOf(0, 1, 2, 3), IntArray(0)),
                        backtrack = solver,
                        backtrackParams = BacktrackParams(randomSeed = 0L),
                        repairSearch = handle.takeIf { reused },
                        bestObjective = 10.0,
                    )
                    assertEquals(cancelled, BacktrackRepair().repair(context) == null, "reused=$reused")
                }
            }
        }
    }

    @Test
    fun `a cancelled backtrack bootstrap should not start a local search fallback`() {
        val problem = selectProblem()
        var expired = false
        val backtrack = object : Optimizer<BacktrackParams> by BacktrackSolver(problem) {
            override fun minimize(objective: Objective, params: BacktrackParams): MinimizeResult {
                expired = true
                return MinimizeResult.Unknown(TerminationReason.Cancelled)
            }
        }
        val alns = Alns(inner = NoFeasibleLs(problem), backtrack = backtrack)

        val result = alns.minimize(selectObjective, LocalSearchParams(
            randomSeed = 0L,
            cancellation = ExecutionControl { expired },
        ))

        assertEquals(TerminationReason.Cancelled, (result as MinimizeResult.Unknown).reason)
    }

    @Test
    fun `backtrack repair should find a strict improvement above the exact double precision limit`() {
        val problem = Problem(1, 0, emptyArray(), emptyArray()).bake()
        val objective = LinearObjective(boolWeights = longArrayOf(1L), constant = 9_007_199_254_740_992L)
        val start = Sample(booleanArrayOf(true), LongArray(0))
        val alns = Alns(
            inner = NoFeasibleLs(problem),
            destroyOperators = listOf(DestroyOperator { FreedVars(intArrayOf(0), IntArray(0)) }),
            repairOperators = listOf(BacktrackRepair()),
            maxIterations = 1,
            backtrack = BacktrackSolver(problem),
            backtrackParams = BacktrackParams(randomSeed = 0L),
        )

        val result = assertIs<MinimizeResult.BestFound>(
            alns.minimize(objective, LocalSearchParams(randomSeed = 0L, initialAssignment = start)),
        )

        assertFalse(result.sample.boolValue(0))
        assertEquals(BigFraction.ofLong(9_007_199_254_740_992L), objective.evaluateExact(result.sample))
    }
}
