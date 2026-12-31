package com.eignex.klause.portfolio

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackRecipe
import com.eignex.klause.backtrack.selector.IndomainMin
import com.eignex.klause.backtrack.selector.SolutionGuided
import com.eignex.klause.bnb.SharedBnbTrees
import com.eignex.klause.boolProblem
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Cardinality
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.global.AllDifferent
import com.eignex.klause.intProblem
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.lp.bounding.LpBacktrackConfig
import com.eignex.klause.lp.bounding.LpConfig
import com.eignex.klause.lp.bounding.LpPlan
import com.eignex.klause.lp.bounding.withLp
import com.eignex.klause.propagation.SharedClause
import com.eignex.klause.propagation.bake
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.result.SolveResult
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.incumbent.IncumbentExchange
import com.eignex.klause.solver.incumbent.IncumbentSource
import com.eignex.klause.solver.incumbent.ModelIdentity
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.stats.SharingChannel
import com.eignex.klause.util.ExecutionControl
import kotlin.concurrent.atomics.AtomicInt
import kotlin.concurrent.atomics.ExperimentalAtomicApi
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class BacktrackWorkerConfigTest {
    @Test
    fun `a worker should read canonical guidance only for the same model and objective`() {
        val problem = boolProblem(8, Cardinality(IntArray(8) { Lit.make(it, true) }, min = 3, max = 8)).bake()
        val objective = LinearObjective(boolWeights = longArrayOf(7L, 3L, 5L, 9L, 1L, 8L, 2L, 6L))
        val exchange = IncumbentExchange.minimizing<Sample>().apply {
            offer(Sample(BooleanArray(8) { it < 3 }, longArrayOf()), 15.0)
        }
        for ((identity, shouldRead) in listOf(ModelIdentity.of(problem, objective) to true,
            ModelIdentity.of(Any(), objective) to false, ModelIdentity.of(problem, Any()) to false)) {
            var reads = 0
            val recipe = BacktrackRecipe("guided") { _, _ ->
                BacktrackParams(
                    randomSeed = 0L, valueSelector = SolutionGuided(IndomainMin),
                    relaxation = LpBacktrackConfig(
                        lpPlan = LpPlan(bounding = true, rootMaxWork = 1L, rootCutHarvest = false),
                    ),
                )
            }
            val worker = BacktrackWorkerConfig(recipe).materializeAlone(problem, objective,
                SharedPools(null, null, identity = identity,
                    acceptedIncumbents = IncumbentSource {
                        reads++
                        exchange.current()
                    }))

            worker.use { it.improvements({ Double.POSITIVE_INFINITY }, ExecutionControl.Never).last() }

            assertEquals(shouldRead, reads > 0)
        }
    }

    private fun signalsOf(recipe: BacktrackRecipe, objective: LinearObjective?, pools: SharedPools): Set<Signal> {
        val problem = boolProblem(3, Cardinality(IntArray(3) { Lit.make(it, true) }, min = 1, max = 3)).bake()
        return BacktrackWorkerConfig(recipe).materializeAlone(problem, objective, pools).use { it.signals }
    }

    private fun allPools() = SharedPools(
        clauses = SharedClausePool(),
        cuts = SharedCutPool(),
        bounds = SharedObjectiveBound(),
        varBounds = SharedVarBounds(0),
    )

    @Test
    fun `an arm should earn cut uses only when it runs a cut separator`() {
        val cases = listOf(
            "lp-aggressive" to true,
            "lp-default" to true,
            "conflictDriven" to false,
            "lp-aggressive capped without separators" to false,
        )
        for ((case, earnsCuts) in cases) {
            val recipe = if (case.endsWith("without separators")) {
                BacktrackCatalog.byLabel("lp-aggressive").capLp(LpConfig.parse("aggressive,-cuts,-circuit"))
            } else {
                BacktrackCatalog.byLabel(case)
            }

            val signals = signalsOf(recipe, LinearObjective(boolWeights = longArrayOf(1L, 2L, 3L)), allPools())

            assertEquals(earnsCuts, Signal.CutUses in signals, case)
        }
    }

    @Test
    fun `a worker should account for a consumed peer import`() {
        for (objective in listOf(null, LinearObjective(boolWeights = longArrayOf(1L, 1L)))) {
            val problem = boolProblem(
                2,
                Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true))),
                Clause(intArrayOf(Lit.make(0, true), Lit.make(1, false))),
            ).bake()
            val pool = SharedClausePool()
            pool.publish(listOf(SharedClause(intArrayOf(Lit.make(0, true)), LongArray(0), 1)), origin = 1)
            val worker = BacktrackWorkerConfig(BacktrackCatalog.byLabel("conflictDriven")).materializeAlone(
                problem, objective, SharedPools(clauses = pool, cuts = null, bounds = null, varBounds = null),
            )

            worker.use {
                if (objective == null) it.solve(ExecutionControl.Never)
                else it.improvements({ Double.POSITIVE_INFINITY }, ExecutionControl.Never).last()
            }

            val stats = assertNotNull(worker.sharingMeter).snapshot()
            assertTrue(stats.channels.getValue(SharingChannel.Clauses).imported > 0L)
        }
    }

    @Test
    fun `lp default worker uses bnb on linear models and backtrack on models with cp globals`() {
        val linearProblem = intProblem(
            Linear.realInterval(
                intVars = intArrayOf(0, 1, 2),
                intCoeffs = doubleArrayOf(1.0, 1.0, 1.0),
                realVars = intArrayOf(),
                realCoeffs = doubleArrayOf(),
                lower = 3.0,
                upper = 6.0,
            ),
            *Array(3) { IntDomain(0, 3) },
        ).bake()
        val globalProblem = intProblem(
            Array(3) { IntDomain(0, 3) },
            Linear(intArrayOf(1, 1, 1), intArrayOf(0, 1, 2), LinearOp.GE, 3),
            AllDifferent(intArrayOf(0, 1, 2)),
        ).bake()
        val objective = LinearObjective(intCoefficients = longArrayOf(1L, 2L, 3L))
        val config = BacktrackWorkerConfig(BacktrackCatalog.byLabel("lp-default"))

        val linearWorker = config.materializeAlone(linearProblem, objective, allPools())
        val globalWorker = config.materializeAlone(globalProblem, objective, allPools())

        val linearResult = linearWorker.use {
            it.improvements({ Double.POSITIVE_INFINITY }, ExecutionControl.Never).last()
        }
        val globalResult = globalWorker.use {
            it.improvements({ Double.POSITIVE_INFINITY }, ExecutionControl.Never).last()
        }

        assertEquals("bnb", linearResult.stats.run.backend)
        assertTrue(globalResult.stats.run.backend != "bnb")
        assertTrue(Contribution.Clause in globalWorker.sharing)
        assertTrue(Contribution.Clause in linearWorker.sharing)
        assertTrue(Contribution.Cut in linearWorker.sharing)
        assertTrue(Contribution.Bound in linearWorker.sharing)
        assertTrue(Contribution.Floor in linearWorker.sharing)
    }

    private fun feasibleLinear() = intProblem(
        Array(3) { IntDomain(0, 2) },
        Linear(intArrayOf(2, 2, 2), intArrayOf(0, 1, 2), LinearOp.GE, 3),
        Linear(intArrayOf(1, 1, 1), intArrayOf(0, 1, 2), LinearOp.LE, 4),
    ).bake()

    @Test
    fun `lp default and lp aggressive solve linear feasibility models through resumable bnb`() {
        val problem = feasibleLinear()
        for (armLabel in listOf("lp-default", "lp-aggressive")) {
            val config = BacktrackWorkerConfig(BacktrackCatalog.byLabel(armLabel))

            val satResult = config.materializeAlone(problem, objective = null, allPools()).use { worker ->
                val handle = assertNotNull(worker.newResumableSolve())
                handle.use { h ->
                    var polls = 0
                    val clock = ExecutionControl { ++polls > 20_000 }
                    var done: SolveResult? = null
                    while (done == null && !clock()) {
                        done = h.runSlice(clock, Long.MAX_VALUE, 2L)
                    }
                    done
                }
            }
            val sat = assertIs<SolveResult.Sat>(satResult)
            assertEquals("bnb", sat.stats.run.backend, armLabel)
            val sum = sat.assignment.ints.sum()
            assertTrue(2L * sum >= 3L && sum <= 4L, armLabel)
        }
    }

    @Test
    fun `lp default and lp aggressive share clauses and cuts but no objective bounds on linear feasibility models`() {
        val problem = feasibleLinear()
        for (armLabel in listOf("lp-default", "lp-aggressive")) {
            val config = BacktrackWorkerConfig(BacktrackCatalog.byLabel(armLabel))

            config.materializeAlone(problem, objective = null, allPools()).use { worker ->
                assertTrue(Contribution.Clause in worker.sharing, armLabel)
                assertTrue(Contribution.Cut in worker.sharing, armLabel)
                assertTrue(Contribution.Floor !in worker.sharing, armLabel)
                assertTrue(Contribution.Bound !in worker.sharing, armLabel)
            }
        }
    }

    @OptIn(ExperimentalAtomicApi::class)
    @Test
    fun `cancelled portfolio run resets shared bnb trees so next invocation solves cleanly`() {
        val problem = intProblem(
            Array(6) { IntDomain(0, 1) },
            Linear(intArrayOf(2, 2, 2, 2, 2, 2), intArrayOf(0, 1, 2, 3, 4, 5), LinearOp.LE, 7),
        ).bake()
        val objective = LinearObjective(intCoefficients = longArrayOf(-2L, -2L, -2L, -2L, -2L, -2L))
        val pools = SharedPools(
            clauses = null,
            cuts = null,
            bounds = null,
            identity = ModelIdentity.of(problem, objective),
            bnbTrees = SharedBnbTrees(),
        )
        val noCuts = LpConfig(overrides = mapOf(com.eignex.klause.lp.bounding.LpTechnique.CUTS to false))
        val recipeA = BacktrackCatalog.byLabel("lp-default").editing { it.withLp(lpConfig = noCuts) }
        val recipeB = BacktrackCatalog.byLabel("lp-aggressive").editing { it.withLp(lpConfig = noCuts) }
        val workerA = BacktrackWorkerConfig(recipeA).materializeAlone(problem, objective, pools)
        val workerB = BacktrackWorkerConfig(recipeB).materializeAlone(problem, objective, pools)
        val portfolio = Portfolio.thompson(workers = listOf(workerA, workerB), lanes = 2).apply {
            evidenceVerification = null
        }

        // First invocation cancels mid-B&B so the shared tree records Stopped.
        val polls = AtomicInt(0)
        val first = portfolio.minimize(ExecutionControl { polls.addAndFetch(1) > 4 })
        assertTrue(first !is MinimizeResult.Optimal, "expected first invocation to stop before proving optimality")

        // Second invocation on the same portfolio must start from a fresh shared tree and prove optimality.
        val second = portfolio.minimize(ExecutionControl.Never)
        val opt = assertIs<MinimizeResult.Optimal>(second)
        assertEquals(-6.0, opt.objective, 1e-6)
    }
}
