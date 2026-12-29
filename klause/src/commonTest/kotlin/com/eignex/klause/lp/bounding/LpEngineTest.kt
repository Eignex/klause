package com.eignex.klause.lp.bounding

import com.eignex.klause.backtrack.lp.LpHints
import com.eignex.klause.backtrack.lp.lpBranchPick
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem
import com.eignex.klause.lp.engine.Basis
import com.eignex.klause.lp.engine.LpScopedMetrics
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.lp.engine.LpVerdict
import com.eignex.klause.lp.engine.PersistentLpSolver
import com.eignex.klause.lp.engine.authoritativeModel
import com.eignex.klause.lp.engine.persistentEngineFactory
import com.eignex.klause.lp.relaxation.CpToLpRelaxation
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.realProblem
import com.eignex.klause.realRow
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.stats.SolveStatsSink
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class LpEngineTest {
    @Test
    fun `a negative objective coefficient should preserve the residue of the minimum long bound`() {
        val equality = Linear(longArrayOf(-1L, 3L), intArrayOf(0, 1), LinearOp.EQ, Long.MIN_VALUE)
        val domains = arrayOf(IntDomain(Long.MAX_VALUE - 4, Long.MAX_VALUE), IntDomain(-2, 0))
        val problem = Problem(0, 2, domains, listOf(equality))
        val objective = LinearObjective(intCoefficients = longArrayOf(1L, 0L))

        val modulus = LpEngine(problem, objective, LpParams(), SolveStatsSink("objective-residue")).use {
            it.objectiveModulus
        }

        assertEquals(Triple(0, 3L, 2L), modulus)
    }

    @Test
    fun `integer box bounds compare exact fractional cutoffs`() {
        val problem = Problem(0, 1, arrayOf(IntDomain(3, 5)), emptyArray())
        val session = PropagationSession(problem)
        LpEngine(problem, LinearObjective(intCoefficients = longArrayOf(1)),
            LpParams(), SolveStatsSink("exact-box-cutoff")).use { engine ->
            val half = BigFraction.ofLong(2).reciprocal()
            for ((cutoff, expected) in listOf(BigFraction.ofLong(5) * half to true,
                BigFraction.ofLong(3) to true, BigFraction.ofLong(7) * half to false)) {
                assertEquals(expected, engine.linearBoundDominates(session, cutoff))
            }
        }
    }

    @Test
    fun `the smallest integer box bound retains exact dominance`() {
        val problem = Problem(0, 1, arrayOf(IntDomain(1, 1)), emptyArray())
        val session = PropagationSession(problem)
        LpEngine(problem, LinearObjective(intCoefficients = longArrayOf(Long.MIN_VALUE)),
            LpParams(), SolveStatsSink("smallest-exact-box-cutoff")).use { engine ->

            val dominated = engine.linearBoundDominates(session, BigFraction.ofLong(Long.MIN_VALUE))

            assertTrue(dominated)
        }
    }

    @Test
    fun `overflowing integer box bounds retain exact dominance`() {
        val problem = Problem(0, 2, Array(2) { IntDomain(1, 1) }, emptyArray())
        val session = PropagationSession(problem)
        val lower = BigFraction.ofLong(Long.MAX_VALUE) * BigFraction.ofLong(2)
        LpEngine(problem, LinearObjective(intCoefficients = LongArray(2) { Long.MAX_VALUE }),
            LpParams(), SolveStatsSink("overflowing-exact-box-cutoff")).use { engine ->
            for ((cutoff, expected) in listOf(lower to true, lower + BigFraction.ONE to false)) {
                assertEquals(expected, engine.linearBoundDominates(session, cutoff))
            }
        }
    }

    @Test
    fun `exact boolean box dominance survives cached contribution overflow`() {
        val problem = Problem(2, 0, emptyArray(), emptyArray())
        val session = PropagationSession(problem)
        LpEngine(problem, LinearObjective(boolWeights = LongArray(2) { Long.MAX_VALUE }),
            LpParams(), SolveStatsSink("overflowing-boolean-box-cutoff")).use { engine ->
            engine.linearLowerBound(LinearObjective(boolWeights = LongArray(2) { Long.MAX_VALUE }), session)
            session.pinBool(0, true)
            session.pinBool(1, true)

            val dominated = engine.linearBoundDominates(session, BigFraction.ONE)

            assertTrue(dominated)
        }
    }

    @Test
    fun `exact boolean box dominance follows a backtrack`() {
        val problem = Problem(2, 0, emptyArray(), emptyArray())
        val session = PropagationSession(problem)
        LpEngine(problem, LinearObjective(boolWeights = longArrayOf(5, -2)),
            LpParams(), SolveStatsSink("trailed-exact-box-cutoff")).use { engine ->
            assertFalse(engine.linearBoundDominates(session, BigFraction.ZERO))
            session.pinBool(0, true)
            assertTrue(engine.linearBoundDominates(session, BigFraction.ZERO))

            session.popToLevel(0)

            assertFalse(engine.linearBoundDominates(session, BigFraction.ZERO))
        }
    }

    @Test
    fun `unreported construction failures should retain their charge in both host ledgers`() {
        val problem = boundedLpEngineProblem()
        val objective = LinearObjective(intCoefficients = LongArray(3) { 1L })
        val base = CpToLpRelaxation(problem, objective).build(PropagationSession(problem))
        for (throwBeforeCreation in listOf(false, true)) {
            var containing = 0L
            var current: LpEngine? = null
            var reported: LpScopedMetrics? = null
            val factory = persistentEngineFactory { request ->
                if (throwBeforeCreation) error("construction failed")
                val child = request.production()
                object : PersistentLpSolver by child {
                    override fun prepareLogicals(token: ExecutionControl): Basis? = error("preparation failed")
                }
            }
            LpEngine(problem, objective, LpParams(lpPlan = LpPlan(bounding = true, componentOwnership = true)),
                SolveStatsSink("failed-preparation-charge"), LpSolveContext(factory), containingWork = {
                    containing += it
                    reported = current?.propagator?.metrics
                }).use { engine ->
                current = engine
                assertTrue(engine.propagator.install(base, assertNotNull(base.model.authoritativeModel())))
                val before = engine.totalSolveWork()
                val containingBefore = containing

                assertFailsWith<IllegalStateException> {
                    engine.propagator.prepare(ExecutionControl.Never, 100_000L)
                }

                val failed = assertNotNull(reported)
                assertEquals(0L, failed.reservedConstructionWork)
                assertEquals(0L, failed.constructionWork)
                assertTrue(failed.measuredPreparationWork > 0L)
                assertEquals(failed.measuredPreparationWork, engine.totalSolveWork() - before)
                assertEquals(failed.measuredPreparationWork, containing - containingBefore)
            }
        }
    }

    @Test
    fun `intervening LP overhead should defer an otherwise scheduled node query`() {
        val problem = boundedLpEngineProblem()
        val sink = SolveStatsSink("intervening-query-funding")
        LpEngine(problem, LinearObjective(intCoefficients = LongArray(3) { 1L }),
            LpParams(lpPlan = LpPlan(bounding = true, boundEvery = 2, boundMaxOpsPerNode = 1L)), sink,
            nodeWorkAllowance = { 1L }).use { engine ->
            val session = PropagationSession(problem)
            engine.pruneNode(session, 100.0, -1, true)
            engine.noteNodeOverhead(128L)

            engine.pruneNode(session, 100.0, -1, true)

            assertEquals(128L, engine.totalSolveWork())
            assertEquals(0.0, sink.snapshot().lp.nodePasses.sum)
        }
    }

    @Test
    fun `required real residual queries should bypass optional query credit`() {
        val problem = boundedLpEngineProblem()
        val sink = SolveStatsSink("residual-query-funding")
        LpEngine(problem, LinearObjective(intCoefficients = LongArray(3) { 1L }),
            LpParams(lpPlan = LpPlan(bounding = true, realResidual = true, boundMaxOpsPerNode = 1L)),
            sink).use { engine ->
            val session = PropagationSession(problem)

            engine.pruneNode(session, 100.0, -1, true)
            val first = sink.snapshot().lp.nodePasses.sum

            engine.pruneNode(session, 100.0, -1, true)

            assertTrue(sink.snapshot().lp.nodePasses.sum > first)
        }
    }

    @Test
    fun `failed queries should retain their source assembly debt`() {
        val problem = boundedLpEngineProblem()
        val sink = SolveStatsSink("failed-query-funding")
        val factory = persistentEngineFactory {
            error("query construction")
        }
        LpEngine(problem, LinearObjective(intCoefficients = LongArray(3) { 1L }),
            LpParams(lpPlan = LpPlan(bounding = true, boundMaxOpsPerNode = 1L)), sink,
            LpSolveContext(factory)).use { engine ->
            val session = PropagationSession(problem)
            assertFailsWith<IllegalStateException> { engine.pruneNode(session, 100.0, -1, true) }
            val failed = sink.snapshot().lp.nodePasses.sum

            assertFalse(engine.pruneNode(session, 100.0, -1, true))

            assertEquals(failed, sink.snapshot().lp.nodePasses.sum)
            assertTrue(sink.snapshot().lp.overheadOps.sum > 0.0)
        }
    }

    @Test
    fun `branch selection spends the shared LP work allowance`() {
        val problem = boundedLpEngineProblem()
        val hints = LpHints(problem.numIntVars, 0)
        LpEngine(problem, LinearObjective(intCoefficients = LongArray(problem.numIntVars) { 1L }),
            LpParams(lpPlan = LpPlan(bounding = true), solveBudgetMillis = 1L),
            SolveStatsSink("branch-guidance-work")).use { engine ->
            val session = PropagationSession(problem)
            val relaxation = assertNotNull(engine.lpRelaxer).build(session)
            hints.record(relaxation, DoubleArray(relaxation.model.n) { 0.5 }, DoubleArray(relaxation.model.m))
            engine.noteNodeOverhead(4_999L)
            assertFalse(engine.lpWorkAllowanceSpent())

            engine.lpBranchPick(session, hints)

            assertTrue(engine.lpWorkAllowanceSpent())
        }
    }

    @Test
    fun `value only points leave the variable ranking allowance available`() {
        val problem = boundedLpEngineProblem()
        val hints = LpHints(problem.numIntVars, 0)
        LpEngine(problem, LinearObjective(intCoefficients = LongArray(problem.numIntVars) { 1L }),
            LpParams(lpPlan = LpPlan(bounding = true), solveBudgetMillis = 1L),
            SolveStatsSink("component-value-work")).use { engine ->
            val session = PropagationSession(problem)
            val relaxation = assertNotNull(engine.lpRelaxer).build(session)
            hints.recordComponentValues(relaxation, DoubleArray(relaxation.model.n))
            engine.noteNodeOverhead(4_999L)

            engine.lpBranchPick(session, hints)

            assertFalse(engine.lpWorkAllowanceSpent())
        }
    }

    @Test
    fun `linear bound should release branch costs when first read after a backtrack`() {
        val problem = Problem(2, 1, arrayOf(IntDomain(0, 1)), emptyArray())
        val session = PropagationSession(problem)
        session.pinBool(0, true)
        session.pinBool(1, true)
        session.popToLevel(1)

        val rootPruned = LpEngine(problem,
            LinearObjective(boolWeights = longArrayOf(5, 2), intCoefficients = longArrayOf(1)),
            LpParams(), SolveStatsSink("late-linear-bound")).use { engine ->
            assertTrue(engine.pruneNode(session, 4.0, -1, true))
            session.popToLevel(0)
            engine.pruneNode(session, 4.0, -1, true)
        }

        assertFalse(rootPruned)
    }

    @Test
    fun `deferring node simplex preserves combinatorial objective pruning`() {
        val problem = Problem(0, 1, arrayOf(IntDomain(1, 2)), emptyList())
        val objective = LinearObjective(intCoefficients = longArrayOf(1))
        val session = PropagationSession(problem)
        boundingEngine(problem, objective, SolveStatsSink("deferred-simplex-objective-bound")).use { engine ->

            val pruned = engine.pruneNode(session, 1.0, -1, true, deferSimplex = true)

            assertTrue(pruned)
        }
    }

    @Test
    fun `a held cutoff row leaves the objective cutoff it refutes to propagation`() {
        val problem = Problem(0, 1, arrayOf(IntDomain(1, 2)), emptyList())
        val objective = LinearObjective(intCoefficients = longArrayOf(1))
        val session = PropagationSession(problem)
        boundingEngine(problem, objective, SolveStatsSink("held-cutoff-row")).use { engine ->
            engine.heldObjectiveCutoff = 1.0

            val pruned = engine.pruneNode(session, 1.0, -1, true, deferSimplex = true)

            assertFalse(pruned)
        }
    }

    @Test
    fun `fixed fractional real leaf should retain its exact contradiction`() {
        val problem = realProblem(
            realRow(intArrayOf(0), doubleArrayOf(0.1), LinearOp.EQ, 0.010000000000000002),
            realLower = doubleArrayOf(0.1),
            realUpper = doubleArrayOf(0.1),
        )
        val sink = SolveStatsSink(backend = "fractional-leaf")
        val session = PropagationSession(problem)

        LpEngine(
            problem,
            LinearObjective(),
            LpParams(lpPlan = LpPlan(bounding = true, realResidual = true)),
            sink,
        ).use { engine ->
            val relaxation = assertNotNull(engine.nodeRelaxation(assertNotNull(engine.lpRelaxer), session))
            assertNotNull(relaxation.model.exactState)
            val result = engine.leafCertify(session)

            assertEquals(LpVerdict.INFEASIBLE, result.verdict, "LP evidence: ${sink.snapshot().lp}")
        }
    }

    @Test
    fun `a leaf whose relaxation assembly is cancelled should be indeterminate`() {
        val problem = realProblem(
            realRow(intArrayOf(0, 1), doubleArrayOf(1.0, -1.0), LinearOp.LE, 0.0),
            realLower = DoubleArray(2),
            realUpper = DoubleArray(2) { 1.0 },
        )
        val params = LpParams(lpPlan = LpPlan(bounding = true, realResidual = true),
            cancellation = ExecutionControl { true })

        val leaf = LpEngine(problem, LinearObjective(), params, SolveStatsSink(backend = "cancelled-leaf")).use {
            it.leafCertify(PropagationSession(problem))
        }

        assertEquals(LpVerdict.INDETERMINATE, leaf.verdict)
    }

    @Test
    fun `size budget should scale linearly in nonzeros without overflowing on large sparse dimensions`() {
        val problem = boundedLpEngineProblem()
        boundingEngine(
            problem,
            LinearObjective(intCoefficients = LongArray(problem.numIntVars) { 1L }),
            SolveStatsSink("nnz-size-budget"),
        ).use { engine ->
            val sparse = engine.sizeBudget(columns = 50_000, rows = 50_000, nonzeros = 150_000L)
            val denser = engine.sizeBudget(columns = 50_000, rows = 50_000, nonzeros = 400_000L)
            val extreme = engine.sizeBudget(columns = Int.MAX_VALUE, rows = Int.MAX_VALUE, nonzeros = Long.MAX_VALUE)

            assertEquals((50_000L + 50_000L + 150_000L) * 64L, sparse)
            assertTrue(denser > sparse)
            assertTrue(denser < 100_000_000L)
            assertEquals(100_000_000L, extreme)

            engine.observeNodeWork(reachedOptimum = true, degenerateColumns = 0,
                columns = 50_000, rows = 50_000, nonzeros = 150_000L)
            assertEquals(sparse, engine.nodeWorkBudget())
        }
    }
}
