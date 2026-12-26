package com.eignex.klause.portfolio

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.boolProblem
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.bool.PseudoBoolean
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.lp.bounding.LpConfig
import com.eignex.klause.lp.bounding.LpPlan
import com.eignex.klause.meta.coreguided.CoreRefinementMode
import com.eignex.klause.model.PbOp
import com.eignex.klause.propagation.SharedClause
import com.eignex.klause.propagation.bake
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.incumbent.CandidateVerifier
import com.eignex.klause.solver.incumbent.CompletedEngineResult
import com.eignex.klause.solver.incumbent.EngineInvocation
import com.eignex.klause.solver.incumbent.EvidenceKind
import com.eignex.klause.solver.incumbent.IncumbentExchange
import com.eignex.klause.solver.incumbent.ModelIdentity
import com.eignex.klause.solver.incumbent.Verification
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.plan.prepareExecutionPlan
import com.eignex.klause.util.ExecutionControl
import com.eignex.kumulant.bandit.univariate.MultiArmedBandit
import com.eignex.kumulant.bandit.univariate.UCB1
import kotlin.random.Random
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class CoreGuidedWorkerConfigTest {
    @Test
    fun `explicit core workers should consume selected seed reason refinement`() {
        val problem = boolProblem(3, Clause(intArrayOf(Lit.make(1, true), Lit.make(2, true)))).bake()
        val objective = LinearObjective(longArrayOf(1, 100, 100))
        var cancelled = false
        val floors = mutableListOf<Double>()
        val recipe = BacktrackCatalog.recipe(BacktrackArm.CoreGuided).editing {
            BacktrackParams(randomSeed = 0L, nativeSat = false, objectiveLowerBoundSink = {
                floors += it
                cancelled = true
            })
        }
        val worker = BacktrackWorkerConfig(recipe).withCoreRefinement(CoreRefinementMode.REASONS)
            .materializeAlone(problem, objective, seed = 3L)

        worker.use {
            requireNotNull(worker.newResumableSearch({ Double.POSITIVE_INFINITY },
                ExecutionControl.Never)).use { handle ->
                val paused = handle.runSlice(ExecutionControl { cancelled }, Long.MAX_VALUE, -1L) {
                    error("unfinished refinement")
                }

                assertNull(paused)
                assertEquals(listOf(100.0), floors)
                assertEquals("100", handle.stats.coreGuided.lowerBound.toString())
                assertEquals(2, handle.stats.coreGuided.largestCore)
            }
        }
    }

    @Test
    fun `catalog worker should retain a completed core bound across cancellation`() {
        val source = boolProblem(
            3,
            Clause(intArrayOf(Lit.make(0, false), Lit.make(1, false))),
            Clause(intArrayOf(Lit.make(1, false), Lit.make(2, false))),
            Clause(intArrayOf(Lit.make(0, false), Lit.make(2, false))),
        )
        val objective = LinearObjective(longArrayOf(-1, -1, -1), constant = 3)
        var cancelled = false
        val floors = mutableListOf<Double>()
        val recipe = BacktrackCatalog.recipe(BacktrackArm.CoreGuided).editing {
            BacktrackParams(randomSeed = 0L, objectiveLowerBoundSink = {
                floors += it
                if (it == 1.0) cancelled = true
            })
        }
        val worker = BacktrackWorkerConfig(recipe).materializeAlone(source.bake(), objective, seed = 3L)
        val handle = requireNotNull(worker.newResumableSearch({ Double.POSITIVE_INFINITY }, ExecutionControl.Never))

        val paused = handle.runSlice(ExecutionControl { cancelled }, Long.MAX_VALUE, -1) { error("unfinished core") }
        assertNull(paused)
        assertEquals(listOf(1.0), floors)
        assertEquals("1", handle.stats.coreGuided.lowerBound.toString())
        cancelled = false
        val result = assertIs<MinimizeResult.Optimal>(
            handle.runSlice(ExecutionControl { cancelled }, Long.MAX_VALUE, -1) {},
        )

        assertEquals(listOf(1.0, 2.0), floors)
        assertEquals(2L, objective.evaluateLong(result.sample))
        assertEquals("2", result.stats.coreGuided.lowerBound.toString())
        handle.close()
        worker.close()
    }

    @Test
    fun `rounded wide completion should not certify a scalar source bound`() {
        val source = Problem(1, 0, emptyArray(), arrayOf(Clause(intArrayOf(Lit.make(0, true)))))
        val problem = source.bake()
        val objective = LinearObjective(longArrayOf(9_007_199_254_740_995L))
        val model = ModelIdentity.of(problem, objective)
        val invocation = EngineInvocation(source.prepareExecutionPlan(objective), model, objective)
        val worker = BacktrackWorkerConfig.byLabel("core-guided").materializeAlone(problem, objective, seed = 3L)
            .let { it.bindSource(SourceWorkerBinding(invocation, provesResults = it.permitsSourceProofs)) }
        val verifier = PortfolioEvidence(model, CandidateVerifier.trusting()).bindInvocation(invocation)
        val handle = requireNotNull(worker.newResumableSearch({ Double.POSITIVE_INFINITY }, ExecutionControl.Never))
        val result = assertIs<MinimizeResult.Optimal>(handle.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1) {})

        val checked = verifier.proof(worker, EvidenceKind.Bound, CompletedEngineResult.Minimize(invocation, result))

        assertEquals("9007199254740995", objective.evaluateExact(result.sample).num.toString())
        assertIs<Verification.Indeterminate>(checked)
        handle.close()
        worker.close()
    }

    @Test
    fun `exact scalar completion should certify its source bound`() {
        val source = Problem(1, 0, emptyArray(), arrayOf(Clause(intArrayOf(Lit.make(0, true)))))
        val problem = source.bake()
        val objective = LinearObjective(longArrayOf(5))
        val model = ModelIdentity.of(problem, objective)
        val invocation = EngineInvocation(source.prepareExecutionPlan(objective), model, objective)
        val worker = CoreGuidedWorkerConfig().materializeAlone(problem, objective, seed = 3L)
            .let { it.bindSource(SourceWorkerBinding(invocation, provesResults = it.permitsSourceProofs)) }
        val verifier = PortfolioEvidence(model, CandidateVerifier.trusting()).bindInvocation(invocation)
        val handle = requireNotNull(worker.newResumableSearch({ Double.POSITIVE_INFINITY }, ExecutionControl.Never))
        val result = assertIs<MinimizeResult.Optimal>(handle.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1) {})

        val checked = verifier.proof(worker, EvidenceKind.Bound, CompletedEngineResult.Minimize(invocation, result))

        assertIs<Verification.Accepted<*, *>>(checked)
        handle.close()
        worker.close()
    }

    @Test
    fun `a numerical scenario should refute core queries without exact certification`() {
        // At most one of each adjacent pair on a five-cycle with at least three true: only the relaxation refutes it
        // before search.
        val pairs = (0 until 5).map { i ->
            PseudoBoolean(longArrayOf(1, 1), intArrayOf(Lit.make(i, true), Lit.make((i + 1) % 5, true)), PbOp.LE, 1)
        }
        val atLeastThree = PseudoBoolean(LongArray(5) { 1 }, IntArray(5) { Lit.make(it, true) }, PbOp.GE, 3)
        val problem = Problem(5, 0, emptyArray(), (pairs + atLeastThree).toTypedArray<Factor>()).bake()
        val objective = LinearObjective(LongArray(5) { 1 })
        val scenario = PortfolioScenario.sequential(Kind.COP).copy(
            numericalLp = true,
            btEdit = { it.copy(nativeSat = false, lpPlan = LpPlan(bounding = true)) },
        )
        val facts = ProblemFacts.of(problem, problemProfileOf(problem, true), LpConfig.AGGRESSIVE, objective)
        val config = PortfolioComposition.compose(scenario, facts).filterIsInstance<CoreGuidedWorkerConfig>().single()
        val worker = config.materializeAlone(problem, objective, seed = 3L)

        val stats = worker.use {
            val search = worker.newResumableSearch({ Double.POSITIVE_INFINITY }, ExecutionControl.Never)
            requireNotNull(search).use { handle ->
                assertIs<MinimizeResult.Infeasible>(handle.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {})
                handle.stats.lp
            }
        }

        assertTrue(stats.infeasible.sum > 0.0)
        assertEquals(0.0, stats.exactFarkasRay.attempts.sum)
    }

    @Test
    fun `core guided worker should wire clauses bounds incumbents and unconditional cutoff sharing`() {
        val factors = buildList<Factor> {
            for (signs in 0..3) {
                add(Clause(intArrayOf(
                    Lit.make(0, true), Lit.make(1, signs and 1 == 0), Lit.make(2, signs and 2 == 0),
                )))
                add(Clause(intArrayOf(
                    Lit.make(3, true), Lit.make(4, true),
                    Lit.make(5, signs and 1 == 0), Lit.make(6, signs and 2 == 0),
                )))
            }
        }
        val source = Problem(8, 0, emptyArray(), factors)
        val problem = source.bake()
        val objective = LinearObjective(longArrayOf(0, 0, 0, 1, 2))
        val model = ModelIdentity.of(problem, objective)
        val invocation = EngineInvocation(source.prepareExecutionPlan(objective), model, objective)
        val clauses = SharedClausePool()
        val bounds = SharedObjectiveBound(identity = model)
        val solutions = IncumbentExchange.minimizing<Sample>()
        val pools = SharedPools(clauses, cuts = null, bounds = bounds, solutions = solutions, identity = model)
        val site = WorkerSite(problem, index = 1, armId = 1, seed = 0L, lsLambda = 1.0, pools = pools)
        val worker = PortfolioBuilder.bindRuntime(
            CoreGuidedWorkerConfig().materialize(site, objective, null),
            invocation,
        )

        assertTrue(Contribution.Clause in worker.sharing)
        assertTrue(Contribution.Floor in worker.sharing)
        worker.use {
            requireNotNull(worker.newResumableSearch({ Double.POSITIVE_INFINITY }, ExecutionControl.Never)).use { h ->
                val result = assertIs<MinimizeResult.Optimal>(
                    h.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {},
                )
                assertEquals(1.0, result.objective)
            }
        }
        assertEquals(1.0, bounds.current())
        val pooledSolution = assertNotNull(solutions.current())
        assertEquals(1.0, pooledSolution.objective)
        assertEquals(problem.numBoolVars, pooledSolution.assignment.numBoolVars)
        val exported = clauses.drainSince(0L).clauses
        assertTrue(exported.isNotEmpty())
        assertTrue(exported.all { clause -> clause.boolLits.all { Lit.variable(it) < problem.numBoolVars } })
    }

    @Test
    fun `core guided worker without continueProductive should close against a shared peer bound`() {
        val source = boolProblem(
            3,
            Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true))),
            Clause(intArrayOf(Lit.make(0, true), Lit.make(2, true))),
            Clause(intArrayOf(Lit.make(1, true), Lit.make(2, true))),
        )
        val problem = source.bake()
        val objective = LinearObjective(longArrayOf(1, 1, 1))
        val model = ModelIdentity.of(problem, objective)
        val invocation = EngineInvocation(source.prepareExecutionPlan(objective), model, objective)
        val pools = SharedPools(
            clauses = SharedClausePool(),
            cuts = null,
            bounds = SharedObjectiveBound(identity = model),
            solutions = IncumbentExchange.minimizing(),
            identity = model,
        )
        val site = WorkerSite(problem, index = 0, armId = 0, seed = 0L, lsLambda = 1.0, pools = pools)
        val worker = PortfolioBuilder.bindRuntime(
            CoreGuidedWorkerConfig(continueProductive = false).materialize(site, objective, null),
            invocation,
        )

        worker.use {
            requireNotNull(worker.newResumableSearch({ 2.0 }, ExecutionControl.Never)).use { handle ->
                val result = assertIs<MinimizeResult.Unknown>(
                    handle.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {},
                )
                assertEquals(TerminationReason.SearchExhausted, result.reason)
                assertEquals("2", result.stats.coreGuided.lowerBound.toString())
            }
        }
        assertEquals(2.0, pools.bounds!!.current())
    }

    @Test
    fun `portfolio builder should allocate a shared clause pool for a backtrack and core guided pair`() {
        val problem = boolProblem(
            4,
            Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true))),
            Clause(intArrayOf(Lit.make(1, true), Lit.make(2, true))),
            Clause(intArrayOf(Lit.make(0, true), Lit.make(2, true))),
        ).bake()
        val objective = LinearObjective(longArrayOf(1, 2, 3, 0))
        val scenario = PortfolioScenario.sequential(Kind.COP)

        val workers = PortfolioBuilder.build(problem, scenario, objective = objective)
        try {
            val core = workers.first { it.label == "bt/core-guided" }
            val peer = workers.first { it.label.startsWith("bt/") && it.label != "bt/core-guided" }
            assertNotNull(core.sharedPools?.clauses)
            assertTrue(core.sharedPools?.clauses === peer.sharedPools?.clauses)
            assertTrue(Contribution.Clause in core.sharing)
        } finally {
            workers.forEach { it.close() }
        }
    }

    @Test
    fun `portfolio with core guided and peer worker should prove optimality with shared clauses and bounds`() {
        val source = boolProblem(
            4,
            Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true))),
            Clause(intArrayOf(Lit.make(0, true), Lit.make(2, true))),
            Clause(intArrayOf(Lit.make(1, true), Lit.make(2, true))),
            Clause(intArrayOf(Lit.make(2, true), Lit.make(3, true))),
        )
        val problem = source.bake()
        val objective = LinearObjective(longArrayOf(1, 1, 1, 5))
        val model = ModelIdentity.of(problem, objective)
        val invocation = EngineInvocation(source.prepareExecutionPlan(objective), model, objective)
        val clauses = SharedClausePool()
        clauses.publish(listOf(SharedClause(intArrayOf(Lit.make(0, true), Lit.make(1, true)), LongArray(0), lbd = 2)))
        val pools = SharedPools(
            clauses = clauses,
            cuts = null,
            bounds = SharedObjectiveBound(identity = model),
            solutions = IncumbentExchange.minimizing(),
            identity = model,
        )
        val core = PortfolioBuilder.bindRuntime(
            CoreGuidedWorkerConfig().materialize(
                WorkerSite(problem, index = 0, armId = 0, seed = 1L, lsLambda = 1.0, pools = pools),
                objective,
                null,
            ),
            invocation,
        )
        val peer = PortfolioBuilder.bindRuntime(
            BacktrackWorkerConfig.byLabel("satOptimized").materialize(
                WorkerSite(problem, index = 1, armId = 1, seed = 1L, lsLambda = 1.0, pools = pools),
                objective,
                null,
            ),
            invocation,
        )
        Portfolio(listOf(core, peer), MultiArmedBandit(2, UCB1(), Random(0))).use { portfolio ->
            val optimal = assertIs<MinimizeResult.Optimal>(portfolio.minimize())
            assertEquals(2L, objective.evaluateLong(optimal.sample))
        }
    }
}
