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
import com.eignex.klause.propagation.SharedClause
import com.eignex.klause.propagation.bake
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.result.SolveResult
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.incumbent.IncumbentExchange
import com.eignex.klause.solver.incumbent.ModelIdentity
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.source.DeferredSourceOutcome
import com.eignex.klause.stats.SharingChannel
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull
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
    fun `diverse should cycle the curated regimes and wrap past the pool`() {
        val curated = AlnsProfile.Curated.map { it.label }
        assertEquals(
            curated,
            AlnsWorkerConfig.diverse(curated.size).map { it.profile.label },
        )
        assertEquals(
            curated + curated.take(2),
            AlnsWorkerConfig.diverse(curated.size + 2).map { it.profile.label },
        )
    }

    @Test
    fun `matched portfolio clauses should reach ALNS repair without leaking conditioned clauses`() {
        // Minimize b0 + 2*b1 + 2*b2 + 2*b3 subject to (b0 | b1 | b2 | b3) and a small unsatisfiable core
        // whenever b0 is false and b4..b7 are forced into conflict via bridge literals.
        val clauses = listOf(
            Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true), Lit.make(2, true), Lit.make(3, true))),
            // Bridge chain implying (~b1 | ~b2) via b4, so a peer clause (~b1 | ~b2) is globally entailed.
            Clause(intArrayOf(Lit.make(1, false), Lit.make(4, true))),
            Clause(intArrayOf(Lit.make(4, false), Lit.make(2, false))),
            // Forces conflicts during pinned fragments where b0=false, b1=false, b2=false, b3=true, b5..b7 vary.
            Clause(intArrayOf(Lit.make(5, true), Lit.make(6, true))),
            Clause(intArrayOf(Lit.make(5, false), Lit.make(6, true))),
            Clause(intArrayOf(Lit.make(5, true), Lit.make(6, false))),
            Clause(intArrayOf(Lit.make(5, false), Lit.make(6, false), Lit.make(0, true), Lit.make(3, true))),
        )
        val problem = Problem(7, 0, emptyArray(), clauses).bake()
        val objective = LinearObjective(boolWeights = longArrayOf(1L, 2L, 2L, 2L, 0L, 0L, 0L))
        val identity = ModelIdentity.of(problem, objective)
        val pool = SharedClausePool(booleanOnly = true)
        val peerClause = SharedClause(
            intArrayOf(Lit.make(1, false), Lit.make(2, false)),
            LongArray(0),
            lbd = 1,
        )
        pool.publish(listOf(peerClause), origin = 7)
        val afterPeer = pool.drainSince(0).cursor
        val solutions = IncumbentExchange.minimizing<Sample>()
        // Seed a suboptimal feasible incumbent (b1=true, b3=true, b5=true, b6=true -> cost 4) so ALNS enters repair.
        val seeded = Sample(booleanArrayOf(false, true, false, true, true, true, true), LongArray(0))
        solutions.offer(seeded, 4.0)
        val tally = ContributionTally()
        val pools = SharedPools(
            clauses = pool,
            cuts = null,
            solutions = solutions,
            contributions = tally,
            identity = identity,
        )
        val worker = AlnsWorkerConfig(AlnsProfile.Default).materialize(
            WorkerSite(problem, index = 1, armId = 1, seed = 3L, lsLambda = 1.0, pools = pools),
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
            val imported = assertNotNull(worker.sharingMeter)
                .snapshot().channels.getValue(SharingChannel.Clauses).imported
            assertTrue(imported >= 1L, "expected ALNS repair to import peer clause from matched pool")
            // Multi-variable discrete cutoff row + fragment binding scope must withhold all repair exports.
            assertTrue(
                pool.drainSince(afterPeer).clauses.isEmpty(),
                "expected ALNS repair under cutoff row and fragment pins not to export conditioned clauses",
            )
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
            WorkerSite(problem, index = 1, armId = 1, seed = 7L, lsLambda = 1.0, pools = pools),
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
        // Publish a source-model clause that would be unsound on a mismatched relaxation if mistakenly imported.
        val sourceClause = SharedClause(intArrayOf(Lit.make(0, false)), LongArray(0), lbd = 1)
        sourcePool.publish(listOf(sourceClause), origin = 9)
        val afterSeed = sourcePool.drainSince(0).cursor
        val solutions = IncumbentExchange.minimizing<Sample>()
        val workers = WeightedClauseWorkers(
            source,
            source.problem.bake(),
            PortfolioScenario(kind = Kind.COP, arms = 1, engine = EngineMix.MIXED, cores = 1),
            hasCompletePeers = true,
            cancellation = ExecutionControl.Never,
        ) {
            SharedPools(clauses = sourcePool, cuts = null, solutions = solutions)
        }
        val worker = workers.materialize(AlnsWorkerConfig(), index = 0, armId = 0, seed = 1L, lsLambda = 1.0, null)
        try {
            val found = assertNotNull(
                worker.improvements({ Double.POSITIVE_INFINITY }, ExecutionControl.Never, maxInstructions = 400L)
                    .filterIsInstance<MinimizeResult.WithSample>()
                    .lastOrNull(),
            )
            assertTrue(found.objective.isFinite())
            val imported = assertNotNull(worker.sharingMeter)
                .snapshot().channels.getValue(SharingChannel.Clauses).imported
            assertEquals(0L, imported)
            assertTrue(sourcePool.drainSince(afterSeed).clauses.isEmpty())
        } finally {
            worker.close()
        }
    }
}
