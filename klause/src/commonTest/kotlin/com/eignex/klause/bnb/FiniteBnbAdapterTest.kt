package com.eignex.klause.bnb

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.intProblem
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.lp.LpTuning
import com.eignex.klause.lp.bounding.LpConfig
import com.eignex.klause.lp.bounding.LpEmphasis
import com.eignex.klause.lp.bounding.LpTechnique
import com.eignex.klause.lp.cut.CutTuning
import com.eignex.klause.lp.engine.Cut
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.lp.engine.Relation
import com.eignex.klause.portfolio.Contribution
import com.eignex.klause.portfolio.ContributionTally
import com.eignex.klause.portfolio.PoolClauseExchange
import com.eignex.klause.portfolio.PoolCutExchange
import com.eignex.klause.portfolio.SharedClausePool
import com.eignex.klause.portfolio.SharedCutPool
import com.eignex.klause.portfolio.SharedVarBounds
import com.eignex.klause.propagation.SharedClause
import com.eignex.klause.propagation.bake
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.incumbent.IncumbentExchange
import com.eignex.klause.solver.incumbent.IncumbentSource
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.stats.SolveStatsSink
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.SparseLongRow
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNull
import kotlin.test.assertTrue

class FiniteBnbAdapterTest {
    // Fractional LP root: 2*x0 + 2*x1 + 2*x2 <= 3 has LP optimum (0.5, 0.5, 0.5) = -1.5, IP optimum -1.0,
    // so KnapsackCover / Gomory / MIR cuts strictly tighten the root LP.
    private fun fractionalCutProblem() = intProblem(
        Array(5) { IntDomain(0, 1) },
        Linear(intArrayOf(2, 2, 2), intArrayOf(0, 1, 2), LinearOp.LE, 3),
        Linear(intArrayOf(2, 2, 2), intArrayOf(2, 3, 4), LinearOp.LE, 3),
        Linear(intArrayOf(2, 2, 2), intArrayOf(0, 3, 4), LinearOp.LE, 3),
    ).bake()

    private fun fractionalCutObjective() = LinearObjective(intCoefficients = longArrayOf(-1, -1, -1, -1, -1))

    @Test
    fun `root cut exchange exports global cuts and imports peer cuts across bnb searches`() {
        val problem = fractionalCutProblem()
        val objective = fractionalCutObjective()
        val cutPool = SharedCutPool()
        val tally = ContributionTally()

        val producerConfig = LpConfig(LpEmphasis.AGGRESSIVE)
        val producerParams = BacktrackParams(
            randomSeed = 0L,
            lpConfig = producerConfig,
            cutExchange = PoolCutExchange(cutPool, origin = 0, tally = tally),
        )
        FiniteBnbSearch(
            problem = problem,
            objective = objective,
            params = producerParams,
            lpConfig = producerConfig,
            solveContext = LpSolveContext.finite(true),
            readExternalBound = { Double.POSITIVE_INFINITY },
        ).use { producer ->
            val opt = assertIs<MinimizeResult.Optimal>(
                producer.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {},
            )
            assertEquals("bnb", opt.stats.run.backend)
            assertEquals(-2.0, opt.objective, 1e-6)
        }

        val exported = cutPool.drainSince(0).cuts
        assertTrue(exported.isNotEmpty(), "expected root cut rounds to export global cuts")
        assertTrue(exported.all { it.source.provenance.global })

        val consumerConfig = LpConfig(overrides = mapOf(LpTechnique.CUTS to false))
        val consumerParams = BacktrackParams(
            randomSeed = 1L,
            lpConfig = consumerConfig,
            cutExchange = PoolCutExchange(cutPool, origin = 1, tally = tally),
        )
        FiniteBnbSearch(
            problem = problem,
            objective = objective,
            params = consumerParams,
            lpConfig = consumerConfig,
            solveContext = LpSolveContext.finite(true),
            readExternalBound = { Double.POSITIVE_INFINITY },
        ).use { consumer ->
            val opt = assertIs<MinimizeResult.Optimal>(
                consumer.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {},
            )
            assertEquals("bnb", opt.stats.run.backend)
            assertEquals(-2.0, opt.objective, 1e-6)
        }

        var cutCredit = 0.0
        tally.drain { contribution, origin, amount ->
            if (contribution == Contribution.Cut && origin == 0) cutCredit += amount
        }
        assertTrue(cutCredit > 0.0, "expected imported peer cuts to credit origin 0")
    }

    @Test
    fun `peer cuts still drain after local root cuts reach maxRootCuts`() {
        val problem = intProblem(
            Array(10) { IntDomain(0, 1) },
            Linear(intArrayOf(2, 2, 2), intArrayOf(0, 1, 2), LinearOp.LE, 3),
            Linear(intArrayOf(2, 2, 2), intArrayOf(2, 3, 4), LinearOp.LE, 3),
            Linear(intArrayOf(2, 2, 2), intArrayOf(0, 3, 4), LinearOp.LE, 3),
            Linear(intArrayOf(2, 2, 2), intArrayOf(5, 6, 7), LinearOp.LE, 3),
            Linear(intArrayOf(2, 2, 2), intArrayOf(7, 8, 9), LinearOp.LE, 3),
            Linear(intArrayOf(2, 2, 2), intArrayOf(5, 8, 9), LinearOp.LE, 3),
        ).bake()
        val objective = LinearObjective(intCoefficients = LongArray(10) { -1L })
        val cutPool = SharedCutPool()
        val tally = ContributionTally()
        val config = LpConfig(LpEmphasis.AGGRESSIVE)

        val consumerParams = BacktrackParams(
            randomSeed = 1L,
            lpConfig = config,
            cutExchange = PoolCutExchange(cutPool, origin = 1, tally = tally),
        )
        FiniteBnbSearch(
            problem = problem,
            objective = objective,
            params = consumerParams,
            lpConfig = config,
            solveContext = LpSolveContext.finite(true),
            readExternalBound = { Double.POSITIVE_INFINITY },
            bnbConfig = BnbConfig(lpTuning = LpTuning(cut = CutTuning(maxRootCuts = 1, maxRootCutsPerRound = 1))),
        ).use { consumer ->
            // Slice 1 harvests a local root cut (reaching maxRootCuts = 1) and pauses before closing.
            val slice1 = consumer.runSlice(ExecutionControl.Never, Long.MAX_VALUE, sliceNodes = 1L) {}
            assertNull(slice1)

            // Now a peer exports additional global cuts to the shared pool.
            val producerParams = BacktrackParams(
                randomSeed = 0L,
                lpConfig = config,
                cutExchange = PoolCutExchange(cutPool, origin = 0, tally = tally),
            )
            FiniteBnbSearch(
                problem = problem,
                objective = objective,
                params = producerParams,
                lpConfig = config,
                solveContext = LpSolveContext.finite(true),
                readExternalBound = { Double.POSITIVE_INFINITY },
            ).use { producer ->
                val opt = assertIs<MinimizeResult.Optimal>(
                    producer.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {},
                )
                assertEquals(-4.0, opt.objective, 1e-6)
            }

            // Resuming consumer drains the peer cuts in funded batches instead of discarding them.
            val done = assertIs<MinimizeResult.Optimal>(
                consumer.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {},
            )
            assertEquals(-4.0, done.objective, 1e-6)
        }

        var cutCredit = 0.0
        tally.drain { contribution, origin, amount ->
            if (contribution == Contribution.Cut && origin == 0) cutCredit += amount
        }
        assertTrue(cutCredit > 0.0, "expected peer cuts arriving after maxRootCuts to still be drained")
    }

    @Test
    fun `conditioned assumptions and non global cuts never leak to shared cut pool`() {
        val problem = fractionalCutProblem()
        val objective = fractionalCutObjective()
        val cutPool = SharedCutPool()
        val config = LpConfig(LpEmphasis.AGGRESSIVE)
        val params = BacktrackParams(
            randomSeed = 0L,
            lpConfig = config,
            assumptions = Assumptions(ints = mapOf(0 to 0L)),
            cutExchange = PoolCutExchange(cutPool, origin = 0),
        )
        FiniteBnbSearch(
            problem = problem,
            objective = objective,
            params = params,
            lpConfig = config,
            solveContext = LpSolveContext.finite(true),
            readExternalBound = { Double.POSITIVE_INFINITY },
        ).use { search ->
            val opt = assertIs<MinimizeResult.Optimal>(
                search.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {},
            )
            assertEquals(-2.0, opt.objective, 1e-6)
        }

        assertTrue(cutPool.drainSince(0).cuts.isEmpty(), "cuts derived under assumptions must never be exported")

        val unconditioned = FiniteBnbAdapter.open(
            problem = problem,
            objective = objective,
            params = BacktrackParams(randomSeed = 0L, lpConfig = config),
            lpConfig = config,
            solveContext = LpSolveContext.finite(true),
            sink = SolveStatsSink(backend = "bnb"),
            boundSupplier = { Double.POSITIVE_INFINITY },
            onLocalIncumbent = { _, _ -> },
            onDualBound = {},
            stop = ExecutionControl.Never,
        )
        val adapter = assertIs<FiniteBnbAdapter.OpenOutcome.Ready>(unconditioned).adapter
        adapter.use {
            val localCut = Cut(
                SparseLongRow.takeSorted(intArrayOf(0), longArrayOf(1L)),
                Relation.LE,
                0L,
                global = false,
            )
            assertEquals(emptyList(), it.exportGlobalCuts())
            assertTrue(!localCut.global)
        }
    }

    @Test
    fun `root bound conflicting with cutoff reduced cost fixing returns ExhaustedByCutoff`() {
        // Row 1: 3*x0 + 3*x1 >= 1 (cost 2*x0 + 100*x1); external cutoff 3.5 triggers root RC fixing x1 = 0.
        // Row 2: 2*x2 + 2*x3 >= 1 (cost 1*x2 + 1*x3); LP optimum has x2 = 0.5 so root branches without closing.
        // After slice 1 pauses, peer publishes global x1 >= 1 which conflicts with root RC fixing x1 <= 0.
        // Because x1 <= 0 relied on cutoff 3.5, the conflict proves only "no solution < 3.5", never Infeasible!
        val problem = intProblem(
            Array(4) { IntDomain(0, 1) },
            Linear(intArrayOf(3, 3), intArrayOf(0, 1), LinearOp.GE, 1),
            Linear(intArrayOf(2, 2), intArrayOf(2, 3), LinearOp.GE, 1),
        ).bake()
        val objective = LinearObjective(intCoefficients = longArrayOf(2L, 100L, 1L, 1L))
        val varBounds = SharedVarBounds(4)
        val lpConfig = LpConfig(overrides = mapOf(LpTechnique.CUTS to false))
        val params = BacktrackParams(
            randomSeed = 0L,
            lpConfig = lpConfig,
            globalVarLowerSupplier = varBounds::lowerOf,
            globalVarUpperSupplier = varBounds::upperOf,
        )
        FiniteBnbSearch(
            problem = problem,
            objective = objective,
            params = params,
            lpConfig = lpConfig,
            solveContext = LpSolveContext.finite(true),
            readExternalBound = { 2.5 },
            bnbConfig = BnbConfig(rootCutRounds = false),
        ).use { search ->
            val slice1 = search.runSlice(ExecutionControl.Never, Long.MAX_VALUE, sliceNodes = 1L) {}
            assertNull(slice1)
            varBounds.publish(1, 1L, 1L, origin = 1)
            val done = search.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {}
            assertTrue(
                done !is MinimizeResult.Infeasible && done !is MinimizeResult.Optimal,
                "conflict between global bound and cutoff-relative RC fixing must return ExhaustedByCutoff, got $done",
            )
            val reason = when (done) {
                is MinimizeResult.Unknown -> done.reason
                is MinimizeResult.BestFound -> done.reason
                else -> error("unexpected $done")
            }
            assertEquals(TerminationReason.SearchExhausted, reason)
        }
    }

    @Test
    fun `shared var bounds publish level zero propagation without leaking reduced cost fixings`() {
        // x3 - x2 >= 2: importing global x2 >= 1 from SharedVarBounds implies x3 >= 3 at level 0,
        // which MUST be published back to SharedVarBounds.
        // Meanwhile external cutoff 3.0 triggers root RC fixing x1 = 0 (cutoff-relative, NOT globally valid),
        // which MUST NEVER leak to SharedVarBounds.
        val problem = intProblem(
            arrayOf(IntDomain(0, 1), IntDomain(0, 1), IntDomain(0, 5), IntDomain(0, 5)),
            Linear(intArrayOf(3, 3), intArrayOf(0, 1), LinearOp.GE, 1),
            Linear(intArrayOf(1, -1), intArrayOf(3, 2), LinearOp.GE, 2),
        ).bake()
        val objective = LinearObjective(intCoefficients = longArrayOf(2L, 100L, 0L, 0L))
        val varBounds = SharedVarBounds(4)
        varBounds.publish(2, 1L, 5L, origin = 1)
        val lpConfig = LpConfig(overrides = mapOf(LpTechnique.CUTS to false))
        val params = BacktrackParams(
            randomSeed = 0L,
            lpConfig = lpConfig,
            globalVarBoundSink = { v, lo, hi -> varBounds.publish(v, lo, hi, origin = 0) },
            globalVarLowerSupplier = varBounds::lowerOf,
            globalVarUpperSupplier = varBounds::upperOf,
        )
        FiniteBnbSearch(
            problem = problem,
            objective = objective,
            params = params,
            lpConfig = lpConfig,
            solveContext = LpSolveContext.finite(true),
            readExternalBound = { 3.0 },
            bnbConfig = BnbConfig(rootCutRounds = false, restartNodeInterval = 1L),
        ).use { search ->
            val opt = assertIs<MinimizeResult.Optimal>(search.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {})
            assertEquals("bnb", opt.stats.run.backend)
            assertEquals(2.0, opt.objective, 1e-6)
        }

        assertEquals(3L, varBounds.lowerOf(3), "level-0 propagated lower bound should be published")
        assertEquals(Long.MAX_VALUE, varBounds.upperOf(1), "cutoff-relative RC fixing must never leak globally")
    }

    @Test
    fun `shared var bounds import at root and on slice resume`() {
        val factors = buildList {
            for (cycle in 0 until 2) {
                val base = cycle * 7
                for (i in 0 until 7) {
                    add(Linear(intArrayOf(1, 1), intArrayOf(base + i, base + (i + 1) % 7), LinearOp.LE, 1))
                }
            }
        }
        val problem = intProblem(Array(14) { IntDomain(0, 1) }, *factors.toTypedArray()).bake()
        val objective = LinearObjective(intCoefficients = LongArray(14) { -1L })
        val varBounds = SharedVarBounds(14)
        var importedCount = 0
        val lpConfig = LpConfig(overrides = mapOf(LpTechnique.CUTS to false))
        val params = BacktrackParams(
            randomSeed = 0L,
            lpConfig = lpConfig,
            globalVarBoundSink = { v, lo, hi -> varBounds.publish(v, lo, hi, origin = 0) },
            globalVarLowerSupplier = varBounds::lowerOf,
            globalVarUpperSupplier = varBounds::upperOf,
            globalVarImportSink = { _, _ -> importedCount++ },
        )
        FiniteBnbSearch(
            problem = problem,
            objective = objective,
            params = params,
            lpConfig = lpConfig,
            solveContext = LpSolveContext.finite(true),
            readExternalBound = { Double.POSITIVE_INFINITY },
            bnbConfig = BnbConfig(rootCutRounds = false),
        ).use { search ->
            val slice1 = search.runSlice(ExecutionControl.Never, Long.MAX_VALUE, sliceNodes = 1L) {}
            assertNull(slice1)
            // Peer publishes valid global bound x0 <= 0 while BnB is paused (even if paused mid-LP!).
            varBounds.publish(0, 0L, 0L, origin = 1)
            val done = assertIs<MinimizeResult.Optimal>(search.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {})
            assertEquals("bnb", done.stats.run.backend)
            assertEquals(0L, done.assignment.ints[0])
            assertEquals(-6.0, done.objective, 1e-6)
        }
        assertTrue(importedCount > 0, "expected peer var bound import to be recorded")
    }

    @Test
    fun `shared clauses import at root and credit peer origin`() {
        // Minimize 5*b0 + 1*x0 + 1*x1 s.t. x0 + x1 >= 1, b0 -> (x0 >= 1), and (b0 \/ b1).
        // Peer global unit clause (b0 = true) pins b0 = true and implies x0 >= 1 at level 0 before root LP build.
        val problem = intProblem(
            arrayOf(IntDomain(0, 1), IntDomain(0, 1)),
            Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.GE, 1),
            Linear.implied(Lit.make(0, true), longArrayOf(1L), intArrayOf(0), LinearOp.GE, 1L),
            Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true))),
            numBoolVars = 2,
        ).bake()
        val objective = LinearObjective(boolWeights = longArrayOf(5L, 0L), intCoefficients = longArrayOf(1L, 1L))
        val pool = SharedClausePool()
        pool.publish(listOf(SharedClause(intArrayOf(Lit.make(0, true)), LongArray(0), 1)), origin = 1)
        val tally = ContributionTally()
        val lpConfig = LpConfig(overrides = mapOf(LpTechnique.CUTS to false))
        val params = BacktrackParams(
            randomSeed = 0L,
            lpConfig = lpConfig,
            clauseExchange = PoolClauseExchange(pool, origin = 0, tally = tally),
        )
        FiniteBnbSearch(
            problem = problem,
            objective = objective,
            params = params,
            lpConfig = lpConfig,
            solveContext = LpSolveContext.finite(true),
            readExternalBound = { Double.POSITIVE_INFINITY },
            bnbConfig = BnbConfig(rootCutRounds = false),
        ).use { search ->
            val res = search.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {}
            val opt = assertIs<MinimizeResult.Optimal>(res, "got $res (backend=${res?.stats?.run?.backend})")
            assertEquals("bnb", opt.stats.run.backend)
            assertTrue(opt.assignment.bools[0])
            assertEquals(1L, opt.assignment.ints[0])
            assertEquals(6.0, opt.objective, 1e-6)
        }
    }

    @Test
    fun `peer cutoff clause proving root unsat reports SearchExhausted instead of Infeasible`() {
        // Problem has feasible solution x0 = 1, x1 = 0 (cost 2) and fractional LP root (x0 = 1/3, bound = 2/3 < 2.5).
        // A peer already found cost 2.5 and published a cutoff-derived unit clause x0 <= 0 and x1 <= 0 (meaning
        // no solution < 2.5 satisfies 3*x0 + 3*x1 >= 1).
        val problem = intProblem(
            arrayOf(IntDomain(0, 1), IntDomain(0, 1)),
            Linear(intArrayOf(3, 3), intArrayOf(0, 1), LinearOp.GE, 1),
        ).bake()
        val objective = LinearObjective(intCoefficients = longArrayOf(2L, 2L))
        val pool = SharedClausePool()
        pool.publish(
            listOf(
                SharedClause(IntArray(0), longArrayOf(0L, 1L, 0L, 0L), 1),
                SharedClause(IntArray(0), longArrayOf(1L, 1L, 0L, 0L), 1),
            ),
            origin = 1,
        )
        val lpConfig = LpConfig(overrides = mapOf(LpTechnique.CUTS to false))
        val params = BacktrackParams(
            randomSeed = 0L,
            lpConfig = lpConfig,
            clauseExchange = PoolClauseExchange(pool, origin = 0),
        )
        FiniteBnbSearch(
            problem = problem,
            objective = objective,
            params = params,
            lpConfig = lpConfig,
            solveContext = LpSolveContext.finite(true),
            readExternalBound = { 2.5 },
            bnbConfig = BnbConfig(rootCutRounds = false),
        ).use { search ->
            val done = search.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {}
            val unknown = assertIs<MinimizeResult.Unknown>(done)
            assertEquals(TerminationReason.SearchExhausted, unknown.reason)
            assertTrue(search.exhaustionBound <= 2.5 + 1e-9)
        }
    }

    @Test
    fun `shared clauses imported on resume tighten open tree without losing soundness`() {
        val factors = buildList {
            for (cycle in 0 until 2) {
                val base = cycle * 7
                for (i in 0 until 7) {
                    add(Linear(intArrayOf(1, 1), intArrayOf(base + i, base + (i + 1) % 7), LinearOp.LE, 1))
                }
            }
        }
        val problem = intProblem(Array(14) { IntDomain(0, 1) }, *factors.toTypedArray()).bake()
        val objective = LinearObjective(intCoefficients = LongArray(14) { -1L })
        val pool = SharedClausePool()
        val lpConfig = LpConfig(overrides = mapOf(LpTechnique.CUTS to false))
        val params = BacktrackParams(
            randomSeed = 0L,
            lpConfig = lpConfig,
            clauseExchange = PoolClauseExchange(pool, origin = 0),
        )
        FiniteBnbSearch(
            problem = problem,
            objective = objective,
            params = params,
            lpConfig = lpConfig,
            solveContext = LpSolveContext.finite(true),
            readExternalBound = { Double.POSITIVE_INFINITY },
            bnbConfig = BnbConfig(rootCutRounds = false),
        ).use { search ->
            val slice1 = search.runSlice(ExecutionControl.Never, Long.MAX_VALUE, sliceNodes = 1L) {}
            assertNull(slice1)
            val quads = longArrayOf(
                0L, 1L, 0L, 0L,
                2L, 1L, 0L, 0L,
                4L, 1L, 0L, 0L,
                6L, 1L, 0L, 0L,
            )
            pool.publish(listOf(SharedClause(IntArray(0), quads, 2)), origin = 1)
            val opt = assertIs<MinimizeResult.Optimal>(search.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {})
            assertEquals("bnb", opt.stats.run.backend)
            assertEquals(-6.0, opt.objective, 1e-6)
        }
    }

    @Test
    fun `pooled incumbents are observed and guide rounding to verified feasible solutions`() {
        val problem = intProblem(
            Array(4) { IntDomain(0, 1) },
            Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.GE, 1),
            Linear(intArrayOf(1, 1), intArrayOf(2, 3), LinearOp.GE, 1),
            Linear(intArrayOf(1, 1), intArrayOf(0, 2), LinearOp.LE, 1),
            Linear(intArrayOf(1, 1), intArrayOf(1, 3), LinearOp.LE, 1),
        ).bake()
        val objective = LinearObjective(intCoefficients = longArrayOf(3L, 1L, 1L, 3L))
        val exchange = IncumbentExchange.minimizing<Sample>().apply {
            offer(Sample(BooleanArray(0), longArrayOf(1L, 0L, 0L, 1L)), 6.0)
        }
        var reads = 0
        val source = IncumbentSource {
            reads++
            exchange.current()
        }
        val lpConfig = LpConfig(overrides = mapOf(LpTechnique.CUTS to false))
        for (numerical in listOf(true, false)) {
            val params = BacktrackParams(
                randomSeed = 0L,
                lpConfig = lpConfig,
                pooledIncumbents = source,
            )
            FiniteBnbSearch(
                problem = problem,
                objective = objective,
                params = params,
                lpConfig = lpConfig,
                solveContext = LpSolveContext.finite(numerical),
                readExternalBound = { Double.POSITIVE_INFINITY },
                bnbConfig = BnbConfig(rootCutRounds = false),
            ).use { search ->
                val opt = assertIs<MinimizeResult.Optimal>(
                    search.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {},
                )
                assertEquals("bnb", opt.stats.run.backend)
                assertEquals(2.0, opt.objective, 1e-6)
                assertEquals(listOf(0L, 1L, 1L, 0L), opt.assignment.ints.toList())
            }
        }
        assertTrue(reads > 0, "expected FiniteBnbAdapter to observe pooledIncumbents")
    }
}
