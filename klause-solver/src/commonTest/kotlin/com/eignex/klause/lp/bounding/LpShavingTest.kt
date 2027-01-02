package com.eignex.klause.lp.bounding
import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackRecipe
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.intProblem
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.SourceIntDomains
import com.eignex.klause.lp.LpTuning
import com.eignex.klause.lp.engine.Basis
import com.eignex.klause.lp.engine.FloatLpResult
import com.eignex.klause.lp.engine.LpExactState
import com.eignex.klause.lp.engine.LpFloatAllowance
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.lp.engine.PersistentLpSolver
import com.eignex.klause.lp.engine.persistentEngineFactory
import com.eignex.klause.lp.engine.production
import com.eignex.klause.portfolio.BacktrackWorkerConfig
import com.eignex.klause.portfolio.PortfolioWorker
import com.eignex.klause.portfolio.SharedObjectiveBound
import com.eignex.klause.portfolio.SharedPools
import com.eignex.klause.portfolio.SharedVarBounds
import com.eignex.klause.portfolio.SourceWorkerBinding
import com.eignex.klause.portfolio.materializeAlone
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.propagation.bake
import com.eignex.klause.realProblem
import com.eignex.klause.reifiedRealRow
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solver.execution.EngineInvocation
import com.eignex.klause.solver.incumbent.EngineInvocation
import com.eignex.klause.solver.incumbent.ModelIdentity
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.plan.prepareExecutionPlan
import com.eignex.klause.solver.presolve.lpHarvestReporting
import com.eignex.klause.stats.SolveStatsSink
import com.eignex.klause.triangleCover
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertTrue

class LpShavingTest {
    @Test
    fun `the redundancy probe should reach a verdict on a model with continuous columns`() {
        // The probe rebuilds the model over the kept rows; dropping the real columns would orphan a real row.
        val p = realProblem(
            Linear(intArrayOf(1), intArrayOf(0), LinearOp.LE, 4),
            reifiedRealRow(Lit.make(0, true), intArrayOf(0), doubleArrayOf(1.0), LinearOp.GE, 0.0),
            numBoolVars = 1,
            intDomains = arrayOf(IntDomain(0, 4)),
            realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(1.0),
        )
        val engine = LpEngine(
            p,
            LinearObjective(intCoefficients = longArrayOf(1L)),
            LpParams(lpPlan = LpPlan(bounding = true)),
            SolveStatsSink(backend = "shave"),
        )
        assertEquals(listOf(0), engine.redundantConstraintReductions(ExecutionControl.Never)
            .droppedIndices.toIntArray().sorted())
    }

    @Test
    fun `the redundancy probe should keep a row whose bound binary64 rounds up to the activity maximum`() {
        val p = intProblem(
            arrayOf(IntDomain(0L, 9_007_199_254_740_996L)),
            Linear(longArrayOf(1L), intArrayOf(0), LinearOp.LE, 9_007_199_254_740_995L),
        )
        val engine = LpEngine(
            p,
            LinearObjective(intCoefficients = longArrayOf(1L)),
            LpParams(lpPlan = LpPlan(bounding = true)),
            SolveStatsSink(backend = "shave"),
        )
        assertEquals(emptyList(), engine.redundantConstraintReductions(ExecutionControl.Never)
            .droppedIndices.toIntArray().sorted())
    }

    @Test
    fun `harvest should keep a necessary row when a coefficient is Long MIN_VALUE`() {
        val problem = intProblem(
            arrayOf(IntDomain(-1L, 0L), IntDomain(0L, 2L)),
            Linear(longArrayOf(Long.MIN_VALUE, -(1L shl 62)), intArrayOf(0, 1), LinearOp.LE, 0L),
        ).bake()

        val harvested = lpHarvestReporting(
            problem,
            LinearObjective(),
            LpPlan(bounding = true, variableShaving = true),
        )

        assertEquals(0, harvested.report.constraintsRemoved)
        val session = PropagationSession(harvested.problem)
        val accepted = session.implyIntAtMost(0, -1L) !is PropagationResult.Unsat &&
            session.implyIntAtMost(1, 0L) !is PropagationResult.Unsat
        assertFalse(accepted)
    }

    @Test
    fun `unbound shaving worker should keep its exhausted incumbent without sharing a floor`() {
        val shaving = ShavingWorkerSetup()
        val bounds = SharedObjectiveBound(identity = shaving.model)
        val pools = SharedPools(null, null, bounds = bounds, identity = shaving.model)
        val worker = shaving.worker(LpPlan(bounding = true, objectiveShaving = true), pools)

        val result = worker.use { it.improvements({ Double.POSITIVE_INFINITY }, ExecutionControl.Never).last() }

        val completed = assertIs<MinimizeResult.BestFound>(result)
        assertEquals(2.0, completed.objective)
        assertEquals(TerminationReason.SearchExhausted, completed.reason)
        assertEquals(Double.NEGATIVE_INFINITY, bounds.current())
    }

    @Test
    fun `source bound shaving worker should publish the floor to the shared bound`() {
        val shaving = ShavingWorkerSetup()
        val bounds = SharedObjectiveBound(identity = shaving.model)
        val pools = SharedPools(null, null, bounds = bounds, identity = shaving.model)
        val worker = shaving.worker(LpPlan(bounding = true, objectiveShaving = true), pools, bindSource = true)

        worker.use { it.improvements({ Double.POSITIVE_INFINITY }, ExecutionControl.Never).last() }

        assertEquals(2.0, bounds.current())
    }

    @Test
    fun `objective shaving should publish the proven floor to the lower bound sink`() {
        val p = triangleCover()
        val obj = LinearObjective(intCoefficients = longArrayOf(0, 0, 0, 1))
        val published = ArrayList<Double>()
        val result = BacktrackSolver(p.bake()).minimize(
            obj,
            BacktrackParams(
                randomSeed = 1L,
                relaxation = LpBacktrackConfig(lpPlan = LpPlan(bounding = true, objectiveShaving = true)),
                objectiveLowerBoundSink = { published.add(it) },
            ),
        )
        assertTrue(result is MinimizeResult.Optimal && result.objectiveValue == 2.0)
        assertTrue(published.any { it >= 2.0 }, "published: $published")
    }

    @Test
    fun `unbound shaving worker should keep its exhausted incumbent without sharing bounds`() {
        val shaving = ShavingWorkerSetup()
        val bounds = SharedVarBounds(4, identity = shaving.model.forObjective(null))
        val pools = SharedPools(null, null, varBounds = bounds, identity = shaving.model)
        val worker = shaving.worker(LpPlan(bounding = true, variableShaving = true), pools)

        val result = worker.use { it.improvements({ Double.POSITIVE_INFINITY }, ExecutionControl.Never).last() }

        val completed = assertIs<MinimizeResult.BestFound>(result)
        assertEquals(2.0, completed.objective)
        assertEquals(TerminationReason.SearchExhausted, completed.reason)
        assertEquals(Long.MIN_VALUE, bounds.lowerOf(3))
    }

    @Test
    fun `source bound shaving worker should publish to the shared bound pool`() {
        val shaving = ShavingWorkerSetup()
        val bounds = SharedVarBounds(4, identity = shaving.model.forObjective(null))
        val pools = SharedPools(null, null, varBounds = bounds, identity = shaving.model)
        val worker = shaving.worker(LpPlan(bounding = true, variableShaving = true), pools, bindSource = true)

        worker.use { it.improvements({ Double.POSITIVE_INFINITY }, ExecutionControl.Never).last() }

        assertEquals(2L, bounds.lowerOf(3))
    }

    private fun problem() = intProblem(Linear(intArrayOf(1), intArrayOf(0), LinearOp.GE, 3), IntDomain(0, 9))

    @Test
    fun `variable shaving should publish a beyond-bake bound to the sink`() {
        val published = HashMap<Int, Pair<Long, Long>>()
        val res = BacktrackSolver(triangleCover().bake()).minimize(
            LinearObjective(intCoefficients = longArrayOf(0, 0, 0, 1)),
            BacktrackParams(
                randomSeed = 1L,
                relaxation = LpBacktrackConfig(lpPlan = LpPlan(bounding = true, variableShaving = true)),
                globalVarBoundSink = { v, lo, hi -> published[v] = lo to hi },
            ),
        )
        assertTrue(res is MinimizeResult.Optimal && res.objectiveValue == 2.0)
        assertEquals(2, published[3]?.first, "published: $published")
    }

    @Test
    fun `importing a shared bound should preserve the optimum`() {
        val res = BacktrackSolver(problem().bake()).minimize(
            LinearObjective(intCoefficients = longArrayOf(1)),
            BacktrackParams(
                randomSeed = 1L,
                globalVarLowerSupplier = { v -> if (v == 0) 3L else Int.MIN_VALUE.toLong() },
                globalVarUpperSupplier = { Int.MAX_VALUE.toLong() },
            ),
        )
        assertTrue(res is MinimizeResult.Optimal && res.objectiveValue == 3.0)
    }

    @Test
    fun `prebake bounds should reuse one retained solver across objective changes`() {
        val problem = intProblem(
            Array(3) { IntDomain(0, 1000) },
            Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.LE, 10),
            Linear(intArrayOf(1, 1), intArrayOf(1, 2), LinearOp.LE, 10),
            Linear(intArrayOf(1, -1), intArrayOf(0, 1), LinearOp.LE, 0),
            Linear(intArrayOf(1, -1), intArrayOf(1, 2), LinearOp.LE, 0),
        )
        var opened = 0
        var primalSolves = 0
        var adopted = 0
        var resolved = 0
        var closed = 0
        val factory = persistentEngineFactory { request ->
            opened++
            val delegate = request.production()
            object : PersistentLpSolver by delegate {
                override fun solvePrimal(warm: Basis?): FloatLpResult? {
                    primalSolves++
                    return delegate.solvePrimal(warm)
                }

                override fun adopt(state: LpExactState, token: ExecutionControl): Boolean {
                    adopted++
                    return delegate.adopt(state, token)
                }

                override fun resolveBounds(allowance: LpFloatAllowance?): FloatLpResult? {
                    resolved++
                    return delegate.resolveBounds(allowance)
                }

                override fun close() {
                    closed++
                    delegate.close()
                }
            }
        }
        val context = LpSolveContext(factory)
        val bounds = LpEngine(
            problem,
            LinearObjective(),
            LpParams(lpPlan = LpPlan(bounding = true)),
            SolveStatsSink(backend = "prebake-reuse"),
            context,
            exactCertifier = ExactLpCertifier(context),
        ).use { it.rootLpBoundsNoBake(ExecutionControl.Never) }

        assertTrue(opened > 0)
        assertTrue(adopted > 0)
        assertTrue(resolved > 0)
        assertTrue(opened < primalSolves + resolved)
        assertEquals(opened, closed)
        assertEquals(5L, bounds.single { it.varId == 0 }.hi)
        assertEquals(5L, bounds.single { it.varId == 1 }.hi)
        assertEquals(10L, bounds.single { it.varId == 2 }.hi)
    }

    @Test
    fun `prebake bounds should stop instead of replaying an unfunded feasibility phase`() {
        val problem = intProblem(
            Array(4) { IntDomain(0, 1000) },
            Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.GE, 10),
            Linear(intArrayOf(1, 1), intArrayOf(1, 2), LinearOp.GE, 10),
            Linear(intArrayOf(1, 1), intArrayOf(2, 3), LinearOp.GE, 10),
            Linear(intArrayOf(1, 1, 1, 1), intArrayOf(0, 1, 2, 3), LinearOp.LE, 40),
        )
        var solves = 0
        val factory = persistentEngineFactory { request ->
            val delegate = request.production()
            object : PersistentLpSolver by delegate {
                override fun solvePrimal(warm: Basis?): FloatLpResult? {
                    solves++
                    return delegate.solvePrimal(warm)
                }

                override fun resolveBounds(allowance: LpFloatAllowance?): FloatLpResult? {
                    solves++
                    return delegate.resolveBounds(allowance)
                }
            }
        }
        val unfundedParams = LpParams(lpPlan = LpPlan(bounding = true))
            .withTuning(LpTuning(bounding = LpBoundingTuning(minNodeWorkOps = 1L, initialNodeWorkOps = 1L)))
        val context = LpSolveContext(factory)
        val unfundedBounds = LpEngine(
            problem,
            LinearObjective(),
            unfundedParams,
            SolveStatsSink(backend = "prebake-unfunded"),
            context,
            exactCertifier = ExactLpCertifier(context),
        ).use { it.rootLpBoundsNoBake(ExecutionControl.Never) }
        val unfundedSolves = solves

        solves = 0
        val fundedBounds = LpEngine(
            problem,
            LinearObjective(),
            LpParams(lpPlan = LpPlan(bounding = true)),
            SolveStatsSink(backend = "prebake-funded"),
            context,
            exactCertifier = ExactLpCertifier(context),
        ).use { it.rootLpBoundsNoBake(ExecutionControl.Never) }
        val fundedSolves = solves

        assertEquals(emptyList(), unfundedBounds)
        assertTrue(fundedBounds.isNotEmpty())
        assertTrue(unfundedSolves > 0)
        assertTrue(unfundedSolves < fundedSolves)
    }

    @Test
    fun `prebake bounds should keep probing after an unbounded side`() {
        val domains = SourceIntDomains.ofDomains(
            arrayOf(IntDomain(-1000, 1000), IntDomain(0, 1000)),
            openLo = booleanArrayOf(true, false),
        )
        val problem = Problem(
            numBoolVars = 0,
            numIntVars = 2,
            declaredIntDomains = domains,
            factors = arrayOf(
                Linear(intArrayOf(1, -1), intArrayOf(0, 1), LinearOp.LE, 5),
                Linear(intArrayOf(1), intArrayOf(1), LinearOp.LE, 5),
            ),
        )
        val bounds = LpEngine(
            problem,
            LinearObjective(),
            LpParams(lpPlan = LpPlan(bounding = true)),
            SolveStatsSink(backend = "prebake-unbounded"),
        ).use { it.rootLpBoundsNoBake(ExecutionControl.Never) }

        assertEquals(10L, bounds.single { it.varId == 0 }.hi)
        assertEquals(5L, bounds.single { it.varId == 1 }.hi)
    }

    private inner class ShavingWorkerSetup {
        private val source = triangleCover()
        private val executable = source.bake()
        private val objective = LinearObjective(intCoefficients = longArrayOf(0, 0, 0, 1))
        val model = ModelIdentity.of(executable, objective)

        fun worker(plan: LpPlan, pools: SharedPools, bindSource: Boolean = false): PortfolioWorker {
            val recipe = BacktrackRecipe("shaving") { _, _ ->
                BacktrackParams(randomSeed = 1L, relaxation = LpBacktrackConfig(lpPlan = plan))
            }
            val worker = BacktrackWorkerConfig(recipe)
                .materializeAlone(executable, objective, pools, seed = 1L)
            if (!bindSource) return worker
            val invocation = EngineInvocation(source.prepareExecutionPlan(objective), model, objective)
            return worker.bindSource(
                SourceWorkerBinding(
                    invocation,
                    sharingInvocation = invocation,
                    provesResults = worker.permitsSourceProofs,
                ),
            )
        }
    }
}
