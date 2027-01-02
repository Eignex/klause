package com.eignex.klause.portfolio
import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.config.KlauseConfig
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.formats.dimacs.Dimacs
import com.eignex.klause.intProblem
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.localsearch.DefinitionalSweep
import com.eignex.klause.lp.bounding.LpConfig
import com.eignex.klause.propagation.PropagationProblem
import com.eignex.klause.propagation.SharedClause
import com.eignex.klause.propagation.bake
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.result.SolveResult
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.incumbent.IncumbentExchange
import com.eignex.klause.solver.incumbent.ModelIdentity
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.portfolio.LpPortfolioSupport
import com.eignex.klause.solver.resources.NodeBudget
import com.eignex.klause.source.DeferredSourceOutcome
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNotSame
import kotlin.test.assertTrue

class AlnsWorkerConfigTest {

    @Test
    fun `inner search should initialize shared definitions before spending moves`() {
        val problem = intProblem(Product(0, 1, 2), IntDomain(1, 3), IntDomain(1, 3), IntDomain(1, 9)).bake()
        val sweep = assertNotNull(DefinitionalSweep.infer(problem))
        val worker = AlnsWorkerConfig().materializeAlone(problem, definitionalSweep = sweep)
        try {
            val result = assertIs<SolveResult.Sat>(worker.solve(ExecutionControl.Never, maxInstructions = 1))

            assertEquals(
                result.assignment.ints[0] * result.assignment.ints[1],
                result.assignment.ints[2],
            )
            assertEquals(0.0, result.stats.ls.moves.sum)
        } finally {
            worker.close()
        }
    }

    @Test
    fun `matched portfolio clauses should steer ALNS repair without leaking conditioned clauses`() {
        // Minimize 1*b0 + 2*b1 + 3*b2 + 4*b3 subject to (b0 | b1 | b2 | b3).
        // Seeding cost 4 (b3=true) enters repair directly; a peer unit (~b0) in the matched pool restricts
        // repair to cost 2 (b1=true, b0=false) instead of reaching cost 1 (b0=true).
        val clauses = listOf(
            Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true), Lit.make(2, true), Lit.make(3, true))),
        )
        val problem = Problem(5, 0, emptyArray(), clauses).bake()
        val objective = LinearObjective(boolWeights = longArrayOf(1L, 2L, 3L, 4L, 0L))
        val identity = ModelIdentity.of(problem, objective)
        val pool = SharedClausePool(booleanOnly = true)
        val peerUnit = SharedClause(intArrayOf(Lit.make(0, false)), LongArray(0), lbd = 1)
        pool.publish(listOf(peerUnit), origin = 7)
        val afterPeer = pool.drainSince(0).cursor
        val solutions = IncumbentExchange.minimizing<Sample>()
        solutions.offer(Sample(booleanArrayOf(false, false, false, true, false), LongArray(0)), 4.0)
        val pools = SharedPools(
            clauses = pool,
            cuts = null,
            solutions = solutions,
            identity = identity,
        )
        val worker = AlnsWorkerConfig(AlnsProfile("wide", 0.60, 0.80)).materialize(
            WorkerSite(problem, index = 1, armId = 1, seed = 3L, pools = pools),
            objective,
            lsObjective = null,
        )
        try {
            val handle = assertNotNull(
                worker.newResumableSearch(
                    { Double.POSITIVE_INFINITY },
                    ExecutionControl.Never,
                    sharedIncumbents = solutions,
                ),
            )
            try {
                handle.runSlice(ExecutionControl.Never, sliceMillis = Long.MAX_VALUE, sliceNodes = 2_000L) {}
            } finally {
                handle.close()
            }
            val best = assertNotNull(solutions.current())
            assertEquals(2.0, best.objective)
            assertFalse(best.assignment.bools[0])
            assertTrue(
                pool.drainSince(afterPeer).clauses.isEmpty(),
                "expected ALNS repair under cutoff row and fragment pins not to export conditioned clauses",
            )
        } finally {
            worker.close()
        }
    }

    @Test
    fun `alns repair should skip multi literal peer clauses instead of draining the full pool`() {
        // Minimize 1*b0 + 2*b1 + 3*b2 subject to (b0 | b1 | b2) and (b3).
        // Peer clause (~b0 | ~b3) is multi-literal; importing it would force b0 = false and block cost 1.
        val clauses = listOf(
            Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true), Lit.make(2, true))),
            Clause(intArrayOf(Lit.make(3, true))),
        )
        val problem = Problem(4, 0, emptyArray(), clauses).bake()
        val objective = LinearObjective(boolWeights = longArrayOf(1L, 2L, 3L, 0L))
        val identity = ModelIdentity.of(problem, objective)
        val pool = SharedClausePool(booleanOnly = true)
        pool.publish(
            listOf(SharedClause(intArrayOf(Lit.make(0, false), Lit.make(3, false)), LongArray(0), lbd = 1)),
            origin = 7,
        )
        val solutions = IncumbentExchange.minimizing<Sample>()
        solutions.offer(Sample(booleanArrayOf(false, false, true, true), LongArray(0)), 3.0)
        val pools = SharedPools(clauses = pool, cuts = null, solutions = solutions, identity = identity)
        val worker = AlnsWorkerConfig(AlnsProfile("wide", 0.75, 1.0)).materialize(
            WorkerSite(problem, index = 1, armId = 1, seed = 3L, pools = pools),
            objective,
            lsObjective = null,
        )
        try {
            val handle = assertNotNull(
                worker.newResumableSearch(
                    { Double.POSITIVE_INFINITY },
                    ExecutionControl.Never,
                    sharedIncumbents = solutions,
                ),
            )
            try {
                handle.runSlice(ExecutionControl.Never, sliceMillis = Long.MAX_VALUE, sliceNodes = 2_000L) {}
            } finally {
                handle.close()
            }
            val best = assertNotNull(solutions.current())
            assertEquals(1.0, best.objective)
            assertTrue(best.assignment.bools[0])
        } finally {
            worker.close()
        }
    }

    @Test
    fun `pinned ALNS repair with a single variable objective should never leak fragment clauses globally`() {
        // True global optimum is x0 = 0 (b0 = true, b1 = false, b2 = false).
        // Under a fragment pinning b1 = true and b2 = true (from the suboptimal incumbent x0 = 2),
        // b0 = true conflicts and learns a fragment-local clause excluding b0 = true.
        val clauses = listOf(
            Clause(intArrayOf(Lit.make(1, false), Lit.make(2, false), Lit.make(0, false), Lit.make(3, true))),
            Clause(
                intArrayOf(
                    Lit.make(1, false), Lit.make(2, false), Lit.make(0, false), Lit.make(3, false), Lit.make(4, true),
                ),
            ),
            Clause(
                intArrayOf(
                    Lit.make(1, false), Lit.make(2, false), Lit.make(0, false), Lit.make(4, false), Lit.make(5, true),
                ),
            ),
            Clause(intArrayOf(Lit.make(1, false), Lit.make(2, false), Lit.make(0, false), Lit.make(5, false))),
        )
        val problem = Problem(
            numBoolVars = 6,
            numIntVars = 1,
            intDomains = arrayOf(IntDomain(0, 2)),
            factors = clauses + Linear.reified(
                Lit.make(0, true),
                longArrayOf(1L),
                intArrayOf(0),
                LinearOp.LE,
                0L,
            ),
        ).bake()
        val objective = LinearObjective(intCoefficients = longArrayOf(1L))
        val identity = ModelIdentity.of(problem, objective)
        val pool = SharedClausePool()
        val solutions = IncumbentExchange.minimizing<Sample>()
        // Suboptimal feasible incumbent: x0 = 2, b0 = false, b1 = true, b2 = true.
        val suboptimal = Sample(booleanArrayOf(false, true, true, false, false, false), longArrayOf(2L))
        solutions.offer(suboptimal, 2.0)
        val pools = SharedPools(clauses = pool, cuts = null, solutions = solutions, identity = identity)
        val worker = AlnsWorkerConfig(AlnsProfile.Default).materialize(
            WorkerSite(problem, index = 1, armId = 1, seed = 7L, pools = pools),
            objective,
            lsObjective = null,
        )
        try {
            val handle = assertNotNull(
                worker.newResumableSearch(
                    { Double.POSITIVE_INFINITY },
                    ExecutionControl.Never,
                    sharedIncumbents = solutions,
                ),
            )
            try {
                handle.runSlice(ExecutionControl.Never, sliceMillis = Long.MAX_VALUE, sliceNodes = 400L) {}
            } finally {
                handle.close()
            }
            assertTrue(pool.drainSince(0).clauses.isEmpty())
            // Verify every clause in the shared pool keeps the true global optimum (x0 = 0) feasible.
            val checkSolver = BacktrackSolver(problem)
            val optimal = assertIs<MinimizeResult.Optimal>(
                checkSolver.minimize(objective, BacktrackParams(clauseExchange = PoolClauseExchange(pool, origin = 9))),
            )
            assertEquals(0.0, optimal.objective)
        } finally {
            worker.close()
        }
    }

    @Test
    fun `weighted ALNS materialization should keep its repair clause pool isolated from the source pool`() {
        val wcnf = """
            h 1 2 3 0
            h 1 4 0
            h -5 0
            5 -1 5 0
            1 -2 5 0
            1 -3 5 0
            1 -4 5 0
        """.trimIndent() + "\n"
        val source = assertNotNull(
            assertIs<DeferredSourceOutcome.Ready>(
                Dimacs.parseWcnf(wcnf).prepare(KlauseConfig.current.problemSettings()),
            ).attachment.weightedClauses,
        )
        val sourcePool = SharedClausePool(booleanOnly = true)
        // Blocking source-model units (~x2, ~x4) would trap repair at cost 5 if mistakenly imported into the
        // weighted relaxation; with isolation, repair improves from the seeded cost-5 incumbent to cost 2.
        sourcePool.publish(
            listOf(
                SharedClause(intArrayOf(Lit.make(1, false)), LongArray(0), lbd = 1),
                SharedClause(intArrayOf(Lit.make(3, false)), LongArray(0), lbd = 1),
            ),
            origin = 9,
        )
        val afterSeed = sourcePool.drainSince(0).cursor
        val solutions = IncumbentExchange.minimizing<Sample>()
        val workers = WeightedClauseWorkers(
            source,
            source.problem.bake(),
            PortfolioScenario(kind = Kind.COP, arms = 1, engine = EngineMix.MIXED, cores = 1),
            hasCompletePeers = true,
            cancellation = ExecutionControl.Never,
        ) { view ->
            val suboptimalSource = Sample(booleanArrayOf(true, false, false, false, false), LongArray(0))
            val extended = assertNotNull(view.extend(suboptimalSource, ExecutionControl.Never))
            solutions.offer(extended, 5.0)
            SharedPools(clauses = sourcePool, cuts = null, solutions = solutions)
        }
        val worker = workers.materialize(
            AlnsWorkerConfig(AlnsProfile("wide", 0.80, 1.0)),
            index = 0,
            armId = 0,
            seed = 1L,
            null,
        )
        try {
            val found = assertNotNull(
                worker.improvements({ Double.POSITIVE_INFINITY }, ExecutionControl.Never, maxInstructions = 500L)
                    .filterIsInstance<MinimizeResult.WithSample>()
                    .lastOrNull(),
            )
            assertEquals(2.0, found.objective)
            assertTrue(sourcePool.drainSince(afterSeed).clauses.isEmpty())
        } finally {
            worker.close()
        }
    }

    @Test
    fun `alns worker should improve mixed integer model with lp guided repair`() {
        val problem = Problem(
            numBoolVars = 0,
            numIntVars = 2,
            intDomains = arrayOf(IntDomain(0, 1), IntDomain(0, 1)),
            factors = arrayOf(
                Linear(
                    intArrayOf(0, 1),
                    doubleArrayOf(1.0, 1.0),
                    intArrayOf(0),
                    doubleArrayOf(1.0),
                    LinearOp.GE,
                    2.0,
                ),
            ),
            numRealVars = 1,
            realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(5.0),
        ).bake()
        val objective = LinearObjective(intCoefficients = longArrayOf(10L, 10L), realCoefficients = doubleArrayOf(1.0))
        val solutions = IncumbentExchange.minimizing<Sample>()
        solutions.offer(Sample(BooleanArray(0), longArrayOf(1L, 1L), doubleArrayOf(0.0)), 20.0)
        val pools = SharedPools(
            clauses = null,
            cuts = null,
            solutions = solutions,
            identity = ModelIdentity.of(problem, objective),
        )
        val lpSupport = LpPortfolioSupport(LpConfig.AGGRESSIVE)
        val worker = AlnsWorkerConfig(
            AlnsProfile("wide", 0.5, 1.0),
            numericalLp = true,
            toleranceCheck = { sample -> sample.ints[0] + sample.ints[1] + sample.reals[0] >= 2.0 - 1e-6 },
        ).withConnectedRepairRelaxation(lpSupport).materialize(
            WorkerSite(problem, index = 0, armId = 0, seed = 1L, pools = pools, relaxation = lpSupport),
            objective,
            lsObjective = null,
        )
        try {
            val best = assertNotNull(
                worker.improvements({ Double.POSITIVE_INFINITY }, ExecutionControl.Never, maxInstructions = 40L)
                    .filterIsInstance<MinimizeResult.WithSample>()
                    .lastOrNull(),
            )
            assertEquals(2.0, best.objective, 1e-6)
        } finally {
            worker.close()
        }
    }

    @Test
    fun `an ALNS invocation should release its shared native posting index`() {
        val clause = Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true)))
        val problem = Problem(2, 0, emptyArray(), listOf(clause)).bake()
        val projection = checkNotNull(PropagationProblem.forNativeWorkers(problem))
        val seed = projection.nativeWatchSeed()
        val worker = AlnsWorkerConfig(nodeBudget = NodeBudget(10))
            .materializeAlone(problem, pools = SharedPools(null, null, nativeProjection = projection))

        Portfolio.thompson(listOf(worker)).use { it.solve() }

        assertNotSame(seed, projection.nativeWatchSeed())
    }
}
