package com.eignex.klause.portfolio

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackRecipe
import com.eignex.klause.backtrack.PooledGuidanceKind
import com.eignex.klause.backtrack.PooledGuidanceObservation
import com.eignex.klause.backtrack.selector.IndomainMin
import com.eignex.klause.backtrack.selector.SolutionGuided
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Cardinality
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.global.AllDifferent
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.lp.bounding.LpConfig
import com.eignex.klause.lp.bounding.LpPlan
import com.eignex.klause.lp.bounding.LpRootPointStage
import com.eignex.klause.lp.bounding.boundedLpEngineProblem
import com.eignex.klause.lp.relaxation.LpSourcePreparation
import com.eignex.klause.propagation.SharedClause
import com.eignex.klause.propagation.bake
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.incumbent.IncumbentExchange
import com.eignex.klause.solver.incumbent.IncumbentSource
import com.eignex.klause.solver.incumbent.ModelIdentity
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.result.SharingChannel
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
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
                    lpPlan = LpPlan(rootBudgetMillis = 0L, rootCutHarvest = false))
            }
            val guided = BacktrackWorkerConfig(recipe).withGuidanceObserver { _, event -> kinds.add(event.kind) }
            val config = if (root) guided.withRootPointObserver { _, event -> rootStages.add(event.stage) } else guided
            val worker = config.materialize(problem, index = 0, armId = 0, seed = 0L, lsLambda = 1.0,
                objective = objective, lsObjective = null, definitionalSweep = null, onEvent = null, pools = null)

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
        val problem = Problem(8, 0, emptyArray(), arrayOf<Factor>(
            Cardinality(IntArray(8) { Lit.make(it, true) }, min = 3, max = 8),
        )).bake()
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
                    lpPlan = LpPlan(bounding = true, rootBudgetMillis = 0L, rootCutHarvest = false))
            }
            val config = BacktrackWorkerConfig(recipe).let { config ->
                if (observed) config.withGuidanceObserver { worker, event ->
                    assertEquals("bt/guided", worker)
                    events += event
                } else config
            }
            val worker = config.materialize(problem, index = 0, armId = 0, seed = 0L, lsLambda = 1.0,
                objective = objective, lsObjective = null, definitionalSweep = null, onEvent = null,
                pools = SharedPools(null, null, identity = ModelIdentity.of(problem, objective),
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
        val problem = Problem(8, 0, emptyArray(), arrayOf<Factor>(
            Cardinality(IntArray(8) { Lit.make(it, true) }, min = 3, max = 8),
        )).bake()
        val objective = LinearObjective(boolWeights = longArrayOf(7L, 3L, 5L, 9L, 1L, 8L, 2L, 6L))
        val exchange = IncumbentExchange.minimizing<Sample>().apply {
            offer(Sample(BooleanArray(8) { it < 3 }, longArrayOf()), 15.0)
        }
        for ((identity, shouldRead) in listOf(ModelIdentity.of(problem, objective) to true,
            ModelIdentity.of(Any(), objective) to false, ModelIdentity.of(problem, Any()) to false)) {
            var reads = 0
            val recipe = BacktrackRecipe("guided") { _, _ ->
                BacktrackParams(randomSeed = 0L, valueSelector = SolutionGuided(IndomainMin),
                    lpPlan = LpPlan(bounding = true, rootBudgetMillis = 0L, rootCutHarvest = false))
            }
            val worker = BacktrackWorkerConfig(recipe).materialize(problem, index = 0, armId = 0,
                seed = 0L, lsLambda = 1.0, objective = objective, lsObjective = null,
                definitionalSweep = null, onEvent = null,
                pools = SharedPools(null, null, identity = identity,
                    acceptedIncumbents = IncumbentSource {
                        reads++
                        exchange.current()
                    }))

            worker.use { it.improvements({ Double.POSITIVE_INFINITY }, ExecutionControl.Never).last() }

            assertEquals(shouldRead, reads > 0)
        }
    }

    @Test
    fun `raw LP recipes should inherit preparation policy without changing techniques`() {
        val params = BacktrackParams(randomSeed = 0L, lpPlan = LpPlan(bounding = true, rootMaxWork = 1234L))
        val recipe = BacktrackRecipe("raw") { _, _ -> params }

        val actual = recipe.capLp(LpConfig.parse("aggressive,preparation=disabled")).build(0L, null)

        assertEquals(params.lpPlan.copy(sourcePreparation = LpSourcePreparation.DISABLED), actual.lpPlan)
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
        val problem = Problem(
            numBoolVars = 3,
            numIntVars = 0,
            intDomains = emptyArray(),
            factors = arrayOf<Factor>(Cardinality(IntArray(3) { Lit.make(it, true) }, min = 1, max = 3)),
        ).bake()
        return BacktrackWorkerConfig(recipe).materialize(
            problem,
            index = 0,
            armId = 0,
            seed = 0L,
            lsLambda = 1.0,
            objective = objective,
            lsObjective = null,
            definitionalSweep = null,
            onEvent = null,
            pools = pools,
        ).use { it.signals }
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
        val problem = Problem(
            numBoolVars = 6,
            numIntVars = 0,
            intDomains = emptyArray(),
            factors = arrayOf<Factor>(Cardinality(IntArray(6) { Lit.make(it, true) }, min = 3, max = 6)),
        ).bake()
        val worker = BacktrackWorkerConfig(BacktrackCatalog.byLabel("conflictDriven")).materialize(
            problem,
            index = 0,
            armId = 0,
            seed = 0L,
            lsLambda = 1.0,
            objective = LinearObjective(boolWeights = longArrayOf(4L, 1L, 6L, 2L, 5L, 3L)),
            lsObjective = null,
            definitionalSweep = null,
            onEvent = null,
            pools = allPools(),
        )

        worker.use { it.improvements({ Double.POSITIVE_INFINITY }, ExecutionControl.Never).last() }

        val sharing = assertNotNull(worker.sharingMeter).snapshot()
        assertTrue(SharingChannel.Clauses in sharing.channels)
        assertTrue(sharing.clauses.getValue("sessions") > 0L)
    }

    @Test
    fun `a worker should account for a consumed peer import and release its filter`() {
        for (objective in listOf(null, LinearObjective(boolWeights = longArrayOf(1L, 1L)))) {
            val problem = Problem(
                numBoolVars = 2,
                numIntVars = 0,
                intDomains = emptyArray(),
                factors = listOf(
                    Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true))),
                    Clause(intArrayOf(Lit.make(0, true), Lit.make(1, false))),
                ),
            ).bake()
            val pool = SharedClausePool(measureMemory = true)
            pool.publish(listOf(SharedClause(intArrayOf(Lit.make(0, true)), LongArray(0), 1)), origin = 1)
            val worker = BacktrackWorkerConfig(BacktrackCatalog.byLabel("conflictDriven")).materialize(
                problem, index = 0, armId = 0, seed = 0L, lsLambda = 1.0,
                objective = objective,
                lsObjective = null, definitionalSweep = null, onEvent = null,
                pools = SharedPools(clauses = pool, cuts = null, bounds = null, varBounds = null),
            )

            worker.use {
                if (objective == null) it.solve(ExecutionControl.Never)
                else it.improvements({ Double.POSITIVE_INFINITY }, ExecutionControl.Never).last()
            }

            val stats = assertNotNull(worker.sharingMeter).snapshot()
            assertTrue(stats.channels.getValue(SharingChannel.Clauses).imported > 0L)
            assertTrue(stats.clauses.getValue("uses") > 0L)
            assertTrue(stats.clauses.getValue("peakLearnedPayloadBytes") > 0L)
            assertEquals(1L, stats.clauses.getValue("peakSharedLearningObserved"))
            assertTrue(stats.clauses.getValue("peakReasonIndexCapacityBytes") > 0L)
            assertTrue(stats.clauses.getValue("peakReasonJournalCapacityBytes") > 0L)
            assertTrue(stats.clauses.getValue("peakSharedLearnedIndexCapacityBytes") > 0L)
            assertTrue(stats.clauses.getValue("peakSharedReasonIndexCapacityBytes") > 0L)
            assertEquals(0L, stats.clauses.getValue("seenCapacityBytes"))
            assertEquals(1L, stats.clauses.getValue("memorySampleStale"))
        }
    }

    @Test
    fun `lp default worker uses bnb on linear models and backtrack on models with cp globals`() {
        val linearProblem = Problem(
            numBoolVars = 0,
            numIntVars = 3,
            intDomains = Array(3) { IntDomain(0, 3) },
            factors = arrayOf<Factor>(
                Linear.realInterval(
                    intVars = intArrayOf(0, 1, 2),
                    intCoeffs = doubleArrayOf(1.0, 1.0, 1.0),
                    realVars = intArrayOf(),
                    realCoeffs = doubleArrayOf(),
                    lower = 3.0,
                    upper = 6.0,
                ),
            ),
        ).bake()
        val globalProblem = Problem(
            numBoolVars = 0,
            numIntVars = 3,
            intDomains = Array(3) { IntDomain(0, 3) },
            factors = arrayOf<Factor>(
                Linear(intArrayOf(1, 1, 1), intArrayOf(0, 1, 2), LinearOp.GE, 3),
                AllDifferent(intArrayOf(0, 1, 2)),
            ),
        ).bake()
        val objective = LinearObjective(intCoefficients = longArrayOf(1L, 2L, 3L))
        val config = BacktrackWorkerConfig(BacktrackCatalog.byLabel("lp-default"))

        val linearWorker = config.materialize(
            linearProblem, index = 0, armId = 0, seed = 0L, lsLambda = 1.0,
            objective = objective, lsObjective = null, definitionalSweep = null, onEvent = null, pools = allPools(),
        )
        val globalWorker = config.materialize(
            globalProblem, index = 0, armId = 0, seed = 0L, lsLambda = 1.0,
            objective = objective, lsObjective = null, definitionalSweep = null, onEvent = null, pools = allPools(),
        )

        val linearResult = linearWorker.use {
            it.improvements({ Double.POSITIVE_INFINITY }, ExecutionControl.Never).last()
        }
        val globalResult = globalWorker.use {
            it.improvements({ Double.POSITIVE_INFINITY }, ExecutionControl.Never).last()
        }

        assertEquals("bnb", linearResult.stats.run.backend)
        assertTrue(globalResult.stats.run.backend != "bnb")
        assertTrue(Contribution.Clause in globalWorker.sharing)
        assertTrue(Contribution.Clause !in linearWorker.sharing)
    }
}
