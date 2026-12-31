package com.eignex.klause.bnb

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.global.AllDifferent
import com.eignex.klause.intProblem
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.lp.bnb.withLpTolerances
import com.eignex.klause.lp.bounding.LpBacktrackConfig
import com.eignex.klause.lp.bounding.LpConfig
import com.eignex.klause.lp.bounding.LpTechnique
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.portfolio.PoolClauseExchange
import com.eignex.klause.portfolio.SharedClausePool
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.propagation.SharedClause
import com.eignex.klause.propagation.bake
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.stats.SolveStatsSink
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNull
import kotlin.test.assertTrue

class FiniteBnbAdapterConflictTest {
    @Test
    fun `exact and numerical lp infeasible child learns farkas nogood and publishes globally`() {
        // 2*x0 + 2*x1 - y <= 2, y <= 1, y in [0, 10], x0,x1 in [0, 1].
        // Root LP is fractional at (1, 0.5, 1) = -3.0; branching x0 = x1 = 1 makes LP infeasible
        // (y >= 2 and y <= 1) while CP cannot see real variable y, yielding Farkas nogood (x0<=0 \/ x1<=0).
        val problem = Problem.of(
            numBoolVars = 0,
            numIntVars = 2,
            intDomains = arrayOf(IntDomain(0, 1), IntDomain(0, 1)),
            factors = listOf(
                Linear.real(
                    intArrayOf(0, 1), doubleArrayOf(2.0, 2.0),
                    intArrayOf(0), doubleArrayOf(-1.0),
                    LinearOp.LE, 2.0,
                ),
                Linear.real(
                    intArrayOf(), doubleArrayOf(),
                    intArrayOf(0), doubleArrayOf(1.0),
                    LinearOp.LE, 1.0,
                ),
            ),
            numRealVars = 1,
            realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(10.0),
        ).bake()
        val objective = LinearObjective(intCoefficients = longArrayOf(-2L, -2L))
        val lpConfig = LpConfig(overrides = mapOf(LpTechnique.CUTS to false))
        val checkReal: (Sample) -> Boolean = { s ->
            val y = s.reals[0]
            y in -1e-6..1.0 + 1e-6 && 2.0 * s.ints[0] + 2.0 * s.ints[1] - y <= 2.0 + 1e-6
        }

        for (numerical in listOf(false, true)) {
            val pool = SharedClausePool()
            val params = BacktrackParams(
                randomSeed = 0L,
                relaxation = LpBacktrackConfig(lpConfig = lpConfig),
                clauseExchange = PoolClauseExchange(pool, origin = 0),
                toleranceCheck = if (numerical) checkReal else null,
            )
            FiniteBnbSearch(
                problem = problem,
                objective = objective,
                params = params,
                lpConfig = lpConfig,
                solveContext = LpSolveContext.finite(numerical),
                readExternalBound = { Double.POSITIVE_INFINITY },
                bnbConfig = BnbConfig(
                    branchingMode = BnbBranchingMode.FIRST_FRACTIONAL,
                    rootCutRounds = false,
                ).withLpTolerances(),
            ).use { search ->
                val opt = assertIs<MinimizeResult.Optimal>(
                    search.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {},
                )
                assertEquals(-2.0, opt.objective, 1e-6)
                if (numerical) {
                    assertEquals(0.0, opt.stats.lp.certified.sum)
                }
            }

            val published = pool.drainSince(0).clauses
            assertTrue(published.isNotEmpty(), "expected Farkas nogood published globally (numerical=$numerical)")

            // Verify every published clause refutes (1, 1) and admits both true optima (1, 0) and (0, 1).
            val check = PropagationSession(problem)
            for (clause in published) assertTrue(check.tryImportClause(clause))
            val iter = check.prepareRestartClauseFixpoint()
            while (iter.hasNext()) {
                val r = iter.next() ?: continue
                assertTrue(r !is PropagationResult.Unsat, "published clause must not refute root")
            }
            val level = check.decisionLevel
            assertTrue(check.pinInt(0, 1L) !is PropagationResult.Unsat)
            assertTrue(check.pinInt(1, 0L) !is PropagationResult.Unsat)
            check.popToLevel(level)
            assertTrue(check.pinInt(0, 0L) !is PropagationResult.Unsat)
            assertTrue(check.pinInt(1, 1L) !is PropagationResult.Unsat)
            check.popToLevel(level)
            val r0 = check.pinInt(0, 1L)
            val refuted = r0 is PropagationResult.Unsat || check.pinInt(1, 1L) is PropagationResult.Unsat
            assertTrue(refuted, "published Farkas clause must refute infeasible (1, 1) (numerical=$numerical)")
            check.releaseRetainedState()
        }
    }

    @Test
    fun `cp propagation conflict in syncToNode learns and publishes sound nogood`() {
        // x0,x1,x2 in [0, 2] with AllDifferent(x0, x1, x2); x3,x4 in [0, 1] with 2*x3 + 2*x4 <= 3,
        // x0 - 2*x3 >= 0, x1 - 2*x3 >= 0; min -8*x3 - 10*x4.
        // Root LP is fractional at x3 = 0.5, x4 = 1 (bound -14); branching x3 >= 1 propagates x0 = x1 = 2
        // and hits an AllDifferent CP conflict inside syncToNode, learning and publishing [x3 <= 0].
        val problem = intProblem(
            arrayOf(IntDomain(0, 2), IntDomain(0, 2), IntDomain(0, 2), IntDomain(0, 1), IntDomain(0, 1)),
            Linear(intArrayOf(2, 2), intArrayOf(3, 4), LinearOp.LE, 3),
            Linear(intArrayOf(1, -2), intArrayOf(0, 3), LinearOp.GE, 0),
            Linear(intArrayOf(1, -2), intArrayOf(1, 3), LinearOp.GE, 0),
            AllDifferent(intArrayOf(0, 1, 2)),
        ).bake()
        val objective = LinearObjective(intCoefficients = longArrayOf(0L, 0L, 0L, -8L, -10L))
        val pool = SharedClausePool()
        val lpConfig = LpConfig(overrides = mapOf(LpTechnique.CUTS to false))
        val params = BacktrackParams(
            randomSeed = 0L,
            relaxation = LpBacktrackConfig(lpConfig = lpConfig),
            clauseExchange = PoolClauseExchange(pool, origin = 0),
        )
        FiniteBnbSearch(
            problem = problem,
            objective = objective,
            params = params,
            lpConfig = lpConfig,
            solveContext = LpSolveContext.finite(true),
            readExternalBound = { Double.POSITIVE_INFINITY },
            bnbConfig = BnbConfig(
                branchingMode = BnbBranchingMode.FIRST_FRACTIONAL,
                rootCutRounds = false,
            ).withLpTolerances(),
        ).use { search ->
            val opt = assertIs<MinimizeResult.Optimal>(
                search.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {},
            )
            assertEquals(-10.0, opt.objective, 1e-6)
            assertEquals(0L, opt.assignment.ints[3])
            assertEquals(1L, opt.assignment.ints[4])
        }

        val published = pool.drainSince(0).clauses
        assertTrue(published.isNotEmpty(), "expected CP conflict in syncToNode to publish a global nogood")

        val check = PropagationSession(problem)
        for (clause in published) assertTrue(check.tryImportClause(clause))
        val iter = check.prepareRestartClauseFixpoint()
        while (iter.hasNext()) {
            val r = iter.next() ?: continue
            assertTrue(r !is PropagationResult.Unsat)
        }
        assertEquals(0L, check.intDomain(3).max)
        assertTrue(check.pinInt(0, 0L) !is PropagationResult.Unsat)
        assertTrue(check.pinInt(1, 1L) !is PropagationResult.Unsat)
        assertTrue(check.pinInt(2, 2L) !is PropagationResult.Unsat)
        assertTrue(check.pinInt(4, 1L) !is PropagationResult.Unsat)
        check.releaseRetainedState()
    }

    @Test
    fun `reduced cost fixing under external cutoff never publishes cutoff dependent global clauses`() {
        // 3*x0 + 3*x1 >= 1, 2*x0 - y <= 0, y <= 1, 2*x2 + 2*x3 >= 1, min 2*x0 + 100*x1 + x2 + x3.
        // True global optimum is (x0=0, x1=1, x2=1, x3=0, y=0) with objective 101.
        // Under external cutoff 10.0, root RC fixing pins x1 = 0, forcing x0 = 1 and making the node LP
        // infeasible (y >= 2 and y <= 1). That conflict rests on cutoff 10.0 and must NEVER publish globally
        // or report global Infeasible.
        val problem = Problem.of(
            numBoolVars = 0,
            numIntVars = 4,
            intDomains = Array(4) { IntDomain(0, 1) },
            factors = listOf(
                Linear(intArrayOf(3, 3), intArrayOf(0, 1), LinearOp.GE, 1),
                Linear.real(
                    intArrayOf(0), doubleArrayOf(2.0),
                    intArrayOf(0), doubleArrayOf(-1.0),
                    LinearOp.LE, 0.0,
                ),
                Linear.real(
                    intArrayOf(), doubleArrayOf(),
                    intArrayOf(0), doubleArrayOf(1.0),
                    LinearOp.LE, 1.0,
                ),
                Linear(intArrayOf(2, 2), intArrayOf(2, 3), LinearOp.GE, 1),
            ),
            numRealVars = 1,
            realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(10.0),
        ).bake()
        val objective = LinearObjective(intCoefficients = longArrayOf(2L, 100L, 1L, 1L))
        val pool = SharedClausePool()
        val lpConfig = LpConfig(overrides = mapOf(LpTechnique.CUTS to false))
        val params = BacktrackParams(
            randomSeed = 0L,
            relaxation = LpBacktrackConfig(lpConfig = lpConfig),
            clauseExchange = PoolClauseExchange(pool, origin = 0),
        )
        FiniteBnbSearch(
            problem = problem,
            objective = objective,
            params = params,
            lpConfig = lpConfig,
            solveContext = LpSolveContext.finite(true),
            readExternalBound = { 10.0 },
            bnbConfig = BnbConfig(rootCutRounds = false).withLpTolerances(),
        ).use { search ->
            val done = search.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {}
            val unknown = assertIs<MinimizeResult.Unknown>(done)
            assertEquals(TerminationReason.SearchExhausted, unknown.reason)
        }

        assertTrue(
            pool.drainSince(0).clauses.isEmpty(),
            "cutoff-tainted RC fixing conflict must never publish global clauses",
        )
    }

    @Test
    fun `conflicts under assumptions register locally without publishing to shared clause pool`() {
        val problem = Problem.of(
            numBoolVars = 0,
            numIntVars = 2,
            intDomains = arrayOf(IntDomain(0, 1), IntDomain(0, 1)),
            factors = listOf(
                Linear.real(
                    intArrayOf(0, 1), doubleArrayOf(2.0, 2.0),
                    intArrayOf(0), doubleArrayOf(-1.0),
                    LinearOp.LE, 2.0,
                ),
                Linear.real(
                    intArrayOf(), doubleArrayOf(),
                    intArrayOf(0), doubleArrayOf(1.0),
                    LinearOp.LE, 1.0,
                ),
            ),
            numRealVars = 1,
            realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(10.0),
        ).bake()
        val objective = LinearObjective(intCoefficients = longArrayOf(-2L, -2L))
        val pool = SharedClausePool()
        val lpConfig = LpConfig(overrides = mapOf(LpTechnique.CUTS to false))
        val params = BacktrackParams(
            randomSeed = 0L,
            relaxation = LpBacktrackConfig(lpConfig = lpConfig),
            assumptions = Assumptions(ints = mapOf(0 to 1L)),
            clauseExchange = PoolClauseExchange(pool, origin = 0),
            toleranceCheck = { s ->
                val y = s.reals[0]
                y in -1e-6..1.0 + 1e-6 && 2.0 * s.ints[0] + 2.0 * s.ints[1] - y <= 2.0 + 1e-6
            },
        )
        FiniteBnbSearch(
            problem = problem,
            objective = objective,
            params = params,
            lpConfig = lpConfig,
            solveContext = LpSolveContext.finite(true),
            readExternalBound = { Double.POSITIVE_INFINITY },
            bnbConfig = BnbConfig(rootCutRounds = false).withLpTolerances(),
        ).use { search ->
            val opt = assertIs<MinimizeResult.Optimal>(
                search.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {},
            )
            assertEquals(-2.0, opt.objective, 1e-6)
            assertEquals(listOf(1L, 0L), opt.assignment.ints.toList())
        }

        assertTrue(pool.drainSince(0).clauses.isEmpty(), "assumptions-scoped conflicts must never publish globally")
    }

    @Test
    fun `conditional row guard premise yields sound farkas nogood`() {
        // b0 -> (2*x0 - y <= 0), y <= 1, x0 >= 1, y in [0, 10], min -10*b0.
        // Fixing b0 = true binds the guarded conditional row, making the LP infeasible and emitting [-b0].
        val problem = Problem.of(
            numBoolVars = 1,
            numIntVars = 1,
            intDomains = arrayOf(IntDomain(1, 1)),
            factors = listOf(
                Linear.real(
                    intArrayOf(0), doubleArrayOf(2.0),
                    intArrayOf(0), doubleArrayOf(-1.0),
                    LinearOp.LE, 0.0,
                    reification = Linear.Reification.IMPLIED,
                    activatorLit = Lit.make(0, true),
                ),
                Linear.real(
                    intArrayOf(), doubleArrayOf(),
                    intArrayOf(0), doubleArrayOf(1.0),
                    LinearOp.LE, 1.0,
                ),
            ),
            numRealVars = 1,
            realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(10.0),
        ).bake()
        val objective = LinearObjective(boolWeights = longArrayOf(-10L))
        val pool = SharedClausePool()
        val lpConfig = LpConfig(overrides = mapOf(LpTechnique.CUTS to false))
        val params = BacktrackParams(
            randomSeed = 0L,
            relaxation = LpBacktrackConfig(lpConfig = lpConfig),
            clauseExchange = PoolClauseExchange(pool, origin = 0),
            toleranceCheck = { s ->
                val y = s.reals[0]
                y in -1e-6..1.0 + 1e-6 && (!s.bools[0] || 2.0 * s.ints[0] - y <= 1e-6)
            },
        )
        FiniteBnbSearch(
            problem = problem,
            objective = objective,
            params = params,
            lpConfig = lpConfig,
            solveContext = LpSolveContext.finite(true),
            readExternalBound = { Double.POSITIVE_INFINITY },
            bnbConfig = BnbConfig(rootCutRounds = false).withLpTolerances(),
        ).use { search ->
            val opt = assertIs<MinimizeResult.Optimal>(
                search.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {},
            )
            assertEquals(0.0, opt.objective, 1e-6)
            assertTrue(!opt.assignment.bools[0])
        }

        val published = pool.drainSince(0).clauses
        assertTrue(published.isNotEmpty(), "expected guarded conditional row conflict to publish [-b0]")
        val check = PropagationSession(problem)
        for (clause in published) assertTrue(check.tryImportClause(clause))
        val iter = check.prepareRestartClauseFixpoint()
        while (iter.hasNext()) {
            val r = iter.next() ?: continue
            assertTrue(r !is PropagationResult.Unsat)
        }
        assertEquals(false, check.boolValue(0))
        check.releaseRetainedState()
    }

    @Test
    fun `restart root reprocessing prunes open tree nodes refuted by learned level zero fixings`() {
        // 2*x0 - y <= 0, y <= 1, 2*x1 + 2*x2 <= 3, min -2*x0 - 2*x1 - 2*x2.
        // Root LP is (0.5, 1, 0.5, y=1) with bound -4.0; true optimum is (0, 1, 0, y=0) = -2.0.
        // After root splits on x0, open node x0 >= 1 is refuted once level-0 learns x0 <= 0, and
        // engine.restart() eagerly prunes that node and raises globalDualBound via root LP reprocessing.
        val problem = Problem.of(
            numBoolVars = 0,
            numIntVars = 3,
            intDomains = Array(3) { IntDomain(0, 1) },
            factors = listOf(
                Linear.real(
                    intArrayOf(0), doubleArrayOf(2.0),
                    intArrayOf(0), doubleArrayOf(-1.0),
                    LinearOp.LE, 0.0,
                ),
                Linear.real(
                    intArrayOf(), doubleArrayOf(),
                    intArrayOf(0), doubleArrayOf(1.0),
                    LinearOp.LE, 1.0,
                ),
                Linear(intArrayOf(2, 2), intArrayOf(1, 2), LinearOp.LE, 3),
            ),
            numRealVars = 1,
            realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(10.0),
        ).bake()
        val objective = LinearObjective(intCoefficients = longArrayOf(-2L, -2L, -2L))
        val pool = SharedClausePool()
        val lpConfig = LpConfig(overrides = mapOf(LpTechnique.CUTS to false))
        val params = BacktrackParams(
            randomSeed = 0L,
            relaxation = LpBacktrackConfig(lpConfig = lpConfig),
            clauseExchange = PoolClauseExchange(pool, origin = 0),
            toleranceCheck = { s ->
                val y = s.reals[0]
                y in -1e-6..1.0 + 1e-6 && 2.0 * s.ints[0] - y <= 1e-6 && 2L * s.ints[1] + 2L * s.ints[2] <= 3L
            },
        )
        val opened = FiniteBnbAdapter.opening(
            problem = problem,
            objective = objective,
            params = params,
            lpConfig = lpConfig,
            solveContext = LpSolveContext.finite(true),
            sink = SolveStatsSink(backend = "bnb"),
            boundSupplier = { Double.POSITIVE_INFINITY },
            onLocalIncumbent = { _, _ -> },
            onDualBound = {},
            stop = ExecutionControl.Never,
        ).complete()
        val adapter = assertIs<FiniteBnbAdapter.OpenOutcome.Ready>(opened).adapter
        adapter.use {
            val engine = BnbEngine(
                adapter = it,
                config = BnbConfig(
                    branchingMode = BnbBranchingMode.FIRST_FRACTIONAL,
                    rootCutRounds = false,
                ).withLpTolerances(),
            )
            // Slice 1 processes root (dual bound -4.0) and splits on x0 into x0 <= 0 and x0 >= 1.
            assertNull(engine.runSlice(ExecutionControl.Never, sliceNodes = 1L))
            val boundBeforeRestart = engine.globalDualBound
            assertEquals(-4.0, boundBeforeRestart, 1e-6)

            // Publish unit clause [x0 <= 0] and trigger restart root reprocessing.
            pool.publish(listOf(SharedClause(IntArray(0), longArrayOf(0L, 1L, 0L, 0L), 1)), origin = 1)
            engine.restart()

            assertEquals(1, engine.tree.openCount, "expected only the x0 <= 0 child to stay open")
            assertTrue(
                engine.globalDualBound > boundBeforeRestart + 0.5,
                "expected root LP reprocessing to raise dual bound from $boundBeforeRestart, " +
                    "got ${engine.globalDualBound}",
            )

            val opt = assertIs<BnbTerminal.Optimal>(engine.run(ExecutionControl.Never))
            assertEquals(-2.0, opt.objective, 1e-6)
        }
    }
}
