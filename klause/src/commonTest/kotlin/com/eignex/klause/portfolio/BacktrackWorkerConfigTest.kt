package com.eignex.klause.portfolio

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackRecipe
import com.eignex.klause.backtrack.PooledGuidanceKind
import com.eignex.klause.backtrack.PooledGuidanceObservation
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
import com.eignex.klause.lp.bounding.LpConfig
import com.eignex.klause.lp.bounding.LpPlan
import com.eignex.klause.lp.bounding.LpRootPointStage
import com.eignex.klause.lp.bounding.boundedLpEngineProblem
import com.eignex.klause.lp.relaxation.LpSourcePreparation
import com.eignex.klause.propagation.SharedClause
import com.eignex.klause.propagation.bake
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.result.SolveResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.incumbent.IncumbentExchange
import com.eignex.klause.solver.incumbent.IncumbentSource
import com.eignex.klause.solver.incumbent.ModelIdentity
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.stats.SharingChannel
import com.eignex.klause.util.ExecutionControl
import kotlin.concurrent.atomics.AtomicBoolean
import kotlin.concurrent.atomics.AtomicInt
import kotlin.concurrent.atomics.ExperimentalAtomicApi
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertSame
import kotlin.test.assertTrue

class BacktrackWorkerConfigTest {
    @Test
    fun `root observation preserves guidance events and improving witnesses`() {
        val problem = boundedLpEngineProblem().bake()
        val objective = LinearObjective(intCoefficients = LongArray(3) { 1L })
        val witnesses = mutableListOf<List<Double>>()
        val guidance = mutableListOf<List<PooledGuidanceKind>>()
        val rootStages = mutableListOf<LpRootPointStage>()
        for (root in listOf(false, true)) {
            val kinds = mutableListOf<PooledGuidanceKind>()
            val recipe = BacktrackRecipe("observed") { _, _ ->
                BacktrackParams(randomSeed = 0L,
                    lpPlan = LpPlan(rootMaxWork = 1L, rootCutHarvest = false))
            }
            val guided = BacktrackWorkerConfig(recipe).withGuidanceObserver { _, event -> kinds.add(event.kind) }
            val config = if (root) guided.withRootPointObserver { _, event -> rootStages.add(event.stage) } else guided
            val worker = config.materializeAlone(problem, objective)

            witnesses.add(worker.use {
                it.improvements({ Double.POSITIVE_INFINITY }, ExecutionControl.Never)
                    .mapNotNull { improvement -> improvement.objectiveValue }.toList()
            })
            guidance.add(kinds)
        }

        assertTrue(witnesses.all { it.isNotEmpty() })
        assertEquals(2.0, witnesses[0].last())
        assertEquals(witnesses[0], witnesses[1])
        assertTrue(guidance.all { kinds ->
            PooledGuidanceKind.ATTEMPT in kinds && PooledGuidanceKind.COMMIT in kinds &&
                PooledGuidanceKind.LOCAL in kinds
        })
        assertEquals(guidance[0], guidance[1])
        assertTrue(LpRootPointStage.CLOSE_BEGIN in rootStages)
        assertTrue(LpRootPointStage.CLOSE_END in rootStages)
        assertTrue(rootStages.indexOf(LpRootPointStage.CLOSE_BEGIN) <
            rootStages.indexOf(LpRootPointStage.CLOSE_END))
    }

    @Test
    fun `guidance observation should preserve cutoff reads and improving witnesses`() {
        val problem = boolProblem(8, Cardinality(IntArray(8) { Lit.make(it, true) }, min = 3, max = 8)).bake()
        val objective = LinearObjective(boolWeights = longArrayOf(7L, 3L, 5L, 9L, 1L, 8L, 2L, 6L))
        val events = mutableListOf<PooledGuidanceObservation>()
        val witnesses = mutableListOf<List<Double>>()
        val reads = mutableListOf<Int>()
        for (observed in listOf(false, true)) {
            var cutoffReads = 0
            val exchange = IncumbentExchange.minimizing<Sample>().apply {
                offer(Sample(BooleanArray(8) { it < 3 }, longArrayOf()), 15.0)
            }
            val recipe = BacktrackRecipe("guided") { _, _ ->
                BacktrackParams(randomSeed = 0L, valueSelector = SolutionGuided(IndomainMin),
                    lpPlan = LpPlan(bounding = true, rootMaxWork = 1L, rootCutHarvest = false))
            }
            val config = BacktrackWorkerConfig(recipe).let { config ->
                if (observed) config.withGuidanceObserver { worker, event ->
                    assertEquals("bt/guided", worker)
                    events += event
                } else config
            }
            val worker = config.materializeAlone(problem, objective,
                SharedPools(null, null, identity = ModelIdentity.of(problem, objective),
                    acceptedIncumbents = exchange))
            witnesses += worker.use {
                it.improvements({
                    cutoffReads++
                    Double.POSITIVE_INFINITY
                },
                    ExecutionControl.Never).mapNotNull { it.objectiveValue }.toList()
            }
            reads += cutoffReads
        }

        assertEquals(witnesses[0], witnesses[1])
        assertEquals(reads[0], reads[1])
        val imported = events.first { it.kind == PooledGuidanceKind.IMPORT }
        assertEquals(1L, imported.version)
        assertEquals(15.0, imported.objective)
        assertEquals(null, imported.localObjective)
        assertTrue(imported.preferred)
        assertTrue(events.any { it.kind == PooledGuidanceKind.COMMIT && it.preferred && it.decision != null })
        assertTrue(events.any { it.kind == PooledGuidanceKind.LOCAL })
        assertTrue(events.groupBy { it.kind }.all { (kind, values) ->
            values.size <= if (kind == PooledGuidanceKind.IMPORT || kind == PooledGuidanceKind.LOCAL) 16 else 128
        })
    }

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
                BacktrackParams(randomSeed = 0L, valueSelector = SolutionGuided(IndomainMin),
                    lpPlan = LpPlan(bounding = true, rootMaxWork = 1L, rootCutHarvest = false))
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

    @Test
    fun `preparation policy should leave a non LP recipe unchanged`() {
        for (mode in LpSourcePreparation.entries) {
            val params = BacktrackParams(randomSeed = 0L, lpPlan = LpPlan(sourcePreparation = mode))
            val recipe = BacktrackRecipe("plain") { _, _ -> params }

            val actual = recipe.capLp(LpConfig.parse("aggressive,preparation=disabled")).build(0L, null)

            assertSame(params, actual)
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
    fun `an optimizing arm should earn the signal of every pool it shares through`() {
        val signals = signalsOf(
            BacktrackCatalog.byLabel("lp-aggressive"),
            LinearObjective(boolWeights = longArrayOf(1L, 2L, 3L)),
            allPools(),
        )

        assertEquals(SEARCH_SIGNALS + setOf(Signal.ClauseUses, Signal.CutUses, Signal.Floor, Signal.BoundUses), signals)
    }

    @Test
    fun `a satisfying arm should earn no objective floor or bound uses`() {
        val signals = signalsOf(BacktrackCatalog.byLabel("conflictDriven"), objective = null, allPools())

        assertEquals(SEARCH_SIGNALS + Signal.ClauseUses, signals)
    }

    @Test
    fun `a materialized arm should record the clause traffic of its search`() {
        val problem = boolProblem(6, Cardinality(IntArray(6) { Lit.make(it, true) }, min = 3, max = 6)).bake()
        val objective = LinearObjective(boolWeights = longArrayOf(4L, 1L, 6L, 2L, 5L, 3L))
        val worker = BacktrackWorkerConfig(BacktrackCatalog.byLabel("conflictDriven"))
            .materializeAlone(problem, objective, allPools())

        worker.use { it.improvements({ Double.POSITIVE_INFINITY }, ExecutionControl.Never).last() }

        val sharing = assertNotNull(worker.sharingMeter).snapshot()
        assertTrue(SharingChannel.Clauses in sharing.channels)
        assertTrue(sharing.clauses.getValue("sessions") > 0L)
    }

    @Test
    fun `a worker should account for a consumed peer import and release its filter`() {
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
            assertTrue(stats.clauses.getValue("uses") > 0L)
            assertEquals(0L, stats.clauses.getValue("seenCapacityBytes"))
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

    @Test
    fun `lp lbtree worker seeds optimal incumbent and proves optimum on linear mip`() {
        val linearProblem = intProblem(
            Array(6) { IntDomain(0, 1) },
            Linear(intArrayOf(400, 10, 7), intArrayOf(0, 1, 2), LinearOp.GE, 7),
            Linear(intArrayOf(10, -3), intArrayOf(1, 5), LinearOp.LE, 8),
            Linear(intArrayOf(2, 2), intArrayOf(3, 4), LinearOp.GE, 1),
        ).bake()
        val objective = LinearObjective(intCoefficients = longArrayOf(100L, 1L, 3L, 1L, 1L, 10L))
        val config = BacktrackWorkerConfig(BacktrackCatalog.byLabel("lp-lbtree"))
        val worker = config.materializeAlone(linearProblem, objective, allPools())
        val results = worker.use {
            it.improvements({ Double.POSITIVE_INFINITY }, ExecutionControl.Never).toList()
        }
        val first = assertIs<MinimizeResult.WithSample>(results.first())
        assertEquals(4.0, first.objective, 1e-6)
        val settled = assertIs<MinimizeResult.BestFound>(results.last())
        assertEquals(TerminationReason.SearchExhausted, settled.reason)
        assertEquals(4.0, settled.objective, 1e-6)
        val x = settled.assignment.ints
        assertTrue(400L * x[0] + 10L * x[1] + 7L * x[2] >= 7L)
        assertTrue(10L * x[1] - 3L * x[5] <= 8L)
        assertTrue(2L * x[3] + 2L * x[4] >= 1L)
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
            val observedSessions = mutableListOf<String>()
            val config = BacktrackWorkerConfig(BacktrackCatalog.byLabel(armLabel))
                .withSessionObserver { label, _ -> observedSessions += label }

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
            assertEquals(listOf("bt/$armLabel"), observedSessions, armLabel)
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

    @Test
    fun `lp default and lp aggressive refute infeasible linear models through bnb`() {
        val problem = intProblem(
            Array(3) { IntDomain(0, 1) },
            Linear(intArrayOf(2, 2, 2), intArrayOf(0, 1, 2), LinearOp.EQ, 3),
        ).bake()
        for (armLabel in listOf("lp-default", "lp-aggressive")) {
            val config = BacktrackWorkerConfig(BacktrackCatalog.byLabel(armLabel))

            val result = config.materializeAlone(problem, objective = null, allPools()).use {
                it.solve(ExecutionControl.Never)
            }

            assertIs<SolveResult.Unsat>(result)
            assertEquals("bnb", result.stats.run.backend, armLabel)
        }
    }

    @Test
    fun `lp default and lp aggressive solve global and pure boolean models outside bnb`() {
        val globalProblem = intProblem(
            Array(3) { IntDomain(0, 3) },
            Linear(intArrayOf(1, 1, 1), intArrayOf(0, 1, 2), LinearOp.GE, 3),
            AllDifferent(intArrayOf(0, 1, 2)),
        ).bake()
        val pureSat = boolProblem(
            2,
            Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true))),
        ).bake()
        for (armLabel in listOf("lp-default", "lp-aggressive")) {
            for ((kind, problem) in listOf("global" to globalProblem, "pure boolean" to pureSat)) {
                val config = BacktrackWorkerConfig(BacktrackCatalog.byLabel(armLabel))

                val result = config.materializeAlone(problem, objective = null, allPools()).use {
                    it.solve(ExecutionControl.Never)
                }

                assertIs<SolveResult.Sat>(result, "$armLabel $kind")
                assertTrue(result.stats.run.backend != "bnb", "$armLabel $kind")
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
        val recipeA = BacktrackCatalog.byLabel("lp-default").editing { it.copy(lpConfig = noCuts) }
        val recipeB = BacktrackCatalog.byLabel("lp-aggressive").editing { it.copy(lpConfig = noCuts) }
        val cancelFirst = AtomicBoolean(false)
        val cancelArmed = AtomicBoolean(true)
        val lpQueries = AtomicInt(0)
        val workerA = BacktrackWorkerConfig(recipeA)
            .withLpQueryObserver { _, _, _ ->
                if (cancelArmed.load() && lpQueries.addAndFetch(1) >= 2) cancelFirst.store(true)
            }
            .materializeAlone(problem, objective, pools)
        val workerB = BacktrackWorkerConfig(recipeB)
            .withLpQueryObserver { _, _, _ ->
                if (cancelArmed.load() && lpQueries.addAndFetch(1) >= 2) cancelFirst.store(true)
            }
            .materializeAlone(problem, objective, pools)
        val portfolio = Portfolio.thompson(workers = listOf(workerA, workerB), lanes = 2).apply {
            evidenceVerification = null
        }

        // First invocation cancels mid-B&B after LP queries begin so the shared tree records Stopped.
        val first = portfolio.minimize(ExecutionControl { cancelFirst.load() })
        assertTrue(first !is MinimizeResult.Optimal, "expected first invocation to stop before proving optimality")

        // Second invocation on the same portfolio must start from a fresh shared tree and prove optimality.
        cancelArmed.store(false)
        val second = portfolio.minimize(ExecutionControl.Never)
        val opt = assertIs<MinimizeResult.Optimal>(second)
        assertEquals(-6.0, opt.objective, 1e-6)
    }
}
