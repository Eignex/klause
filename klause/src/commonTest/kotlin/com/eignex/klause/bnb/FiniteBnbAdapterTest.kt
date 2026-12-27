package com.eignex.klause.bnb

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.NodeBudget
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.global.AllDifferent
import com.eignex.klause.intProblem
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.intdomain.intDomainFromSurvivors
import com.eignex.klause.lp.LpTuning
import com.eignex.klause.lp.bounding.LpConfig
import com.eignex.klause.lp.bounding.LpEmphasis
import com.eignex.klause.lp.bounding.LpTechnique
import com.eignex.klause.lp.cut.CutTuning
import com.eignex.klause.lp.engine.Cut
import com.eignex.klause.lp.engine.ExactLpBounds
import com.eignex.klause.lp.engine.ExactLpColumn
import com.eignex.klause.lp.engine.ExactLpNumber
import com.eignex.klause.lp.engine.ExactLpRow
import com.eignex.klause.lp.engine.ExactLpRowTerms
import com.eignex.klause.lp.engine.ExactLpSide
import com.eignex.klause.lp.engine.LpScopedRow
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.lp.engine.Relation
import com.eignex.klause.lp.primal.LpPrimalTuning
import com.eignex.klause.portfolio.Contribution
import com.eignex.klause.portfolio.ContributionTally
import com.eignex.klause.portfolio.PoolClauseExchange
import com.eignex.klause.portfolio.PoolCutExchange
import com.eignex.klause.portfolio.SharedClausePool
import com.eignex.klause.portfolio.SharedCutPool
import com.eignex.klause.portfolio.SharedVarBounds
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.propagation.SharedClause
import com.eignex.klause.propagation.bake
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.result.SolveResult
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
import kotlin.test.assertNotNull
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
            // Maximum independent set on the second 7-cycle has size 3, so 4*x0 <= sum(x7..x13) implies x0 == 0
            // globally while remaining fractional at the root LP (where sum(x7..x13) = 3.5 permits x0 = 0.875).
            add(
                Linear(
                    intArrayOf(4, -1, -1, -1, -1, -1, -1, -1),
                    intArrayOf(0, 7, 8, 9, 10, 11, 12, 13),
                    LinearOp.LE,
                    0,
                ),
            )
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
                lpConfig = lpConfig,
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
                ),
            ).use { search ->
                val opt = assertIs<MinimizeResult.Optimal>(
                    search.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {},
                )
                assertEquals("bnb", opt.stats.run.backend)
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
            bnbConfig = BnbConfig(
                branchingMode = BnbBranchingMode.FIRST_FRACTIONAL,
                rootCutRounds = false,
            ),
        ).use { search ->
            val opt = assertIs<MinimizeResult.Optimal>(
                search.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {},
            )
            assertEquals("bnb", opt.stats.run.backend)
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
            lpConfig = lpConfig,
            clauseExchange = PoolClauseExchange(pool, origin = 0),
        )
        FiniteBnbSearch(
            problem = problem,
            objective = objective,
            params = params,
            lpConfig = lpConfig,
            solveContext = LpSolveContext.finite(true),
            readExternalBound = { 10.0 },
            bnbConfig = BnbConfig(rootCutRounds = false),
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
            lpConfig = lpConfig,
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
            bnbConfig = BnbConfig(rootCutRounds = false),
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
            lpConfig = lpConfig,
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
            bnbConfig = BnbConfig(rootCutRounds = false),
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
            lpConfig = lpConfig,
            clauseExchange = PoolClauseExchange(pool, origin = 0),
            toleranceCheck = { s ->
                val y = s.reals[0]
                y in -1e-6..1.0 + 1e-6 && 2.0 * s.ints[0] - y <= 1e-6 && 2L * s.ints[1] + 2L * s.ints[2] <= 3L
            },
        )
        val opened = FiniteBnbAdapter.open(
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
        )
        val adapter = assertIs<FiniteBnbAdapter.OpenOutcome.Ready>(opened).adapter
        adapter.use {
            val engine = BnbEngine(
                adapter = it,
                config = BnbConfig(
                    branchingMode = BnbBranchingMode.FIRST_FRACTIONAL,
                    rootCutRounds = false,
                    restartNodeInterval = 0L,
                ),
            )
            // Slice 1 processes root (dual bound -4.0) and splits on x0 into x0 <= 0 and x0 >= 1.
            assertNull(engine.runSlice(ExecutionControl.Never, sliceNodes = 1L))
            val boundBeforeRestart = engine.globalDualBound
            assertEquals(-4.0, boundBeforeRestart, 1e-6)

            // Publish unit clause [x0 <= 0] and trigger restart root reprocessing.
            pool.publish(listOf(SharedClause(IntArray(0), longArrayOf(0L, 1L, 0L, 0L), 1)), origin = 1)
            engine.restart()

            assertTrue(engine.stats.prunedByPropagation > 0L, "expected restart to prune refuted open node x0 >= 1")
            assertTrue(
                engine.globalDualBound > boundBeforeRestart + 0.5,
                "expected root LP reprocessing to raise dual bound from $boundBeforeRestart, " +
                    "got ${engine.globalDualBound}",
            )

            val opt = assertIs<BnbTerminal.Optimal>(engine.run(ExecutionControl.Never))
            assertEquals(-2.0, opt.objective, 1e-6)
        }
    }

    @Test
    fun `reduced cost fixing stays sound after slice resume when fixed column changes reduced cost sign`() {
        // 6-binary MIP reproducing the p0282 failure shape:
        //   min 100*x0 + 1*x1 + 3*x2 + 1*x3 + 1*x4 + 10*x5
        //   400*x0 + 10*x1 + 7*x2 >= 7
        //   10*x1 - 3*x5 <= 8
        //   2*x3 + 2*x4 >= 1
        // At root LP: x=(0, 0.7, 0, 0.5, 0, 0), obj=1.2, y0=0.1, y1=0, rc(x0)=+60 -> cutoff 15.0 RC-fixes x0=0.
        // After slice 1 pauses, slice 2 resumes via syncSharedStateAtRoot (which pops cpTrail to root).
        // In child x1=0: workingModel keeps x0=0 fixed, forcing x2=1, so y0=3/7 and rc(x0)=100-1200/7=-71.43.
        // True optimum is x=(0, 0, 1, 1, 0, 0) with objective 4.0 (x1=1 branch has optimum 12.0).
        val problem = intProblem(
            Array(6) { IntDomain(0, 1) },
            Linear(intArrayOf(400, 10, 7), intArrayOf(0, 1, 2), LinearOp.GE, 7),
            Linear(intArrayOf(10, -3), intArrayOf(1, 5), LinearOp.LE, 8),
            Linear(intArrayOf(2, 2), intArrayOf(3, 4), LinearOp.GE, 1),
        ).bake()
        val objective = LinearObjective(intCoefficients = longArrayOf(100L, 1L, 3L, 1L, 1L, 10L))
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
            readExternalBound = { 15.0 },
            bnbConfig = BnbConfig(
                branchingMode = BnbBranchingMode.FIRST_FRACTIONAL,
                rootCutRounds = false,
            ),
        ).use { search ->
            val slice1 = search.runSlice(ExecutionControl.Never, Long.MAX_VALUE, sliceNodes = 1L) {}
            assertNull(slice1, "expected root slice to pause after branching")
            val done = assertIs<MinimizeResult.Optimal>(
                search.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {},
            )
            assertEquals(4.0, done.objective, 1e-6)
            assertEquals(0L, done.assignment.ints[0])
            assertEquals(0L, done.assignment.ints[1])
            assertEquals(1L, done.assignment.ints[2])
        }
    }

    @Test
    fun `reduced cost fixing forwards cp propagated consequences to node lp`() {
        // 2*x0 + x1 >= 2 with x0, x1 in [0, 2] and cost 100*x0 + 0*x1.
        // At root LP: x0=0, x1=2 (neither fixed in workingModel). With cutoff 5.0, RC fixing pins x0 <= 0,
        // CP propagation immediately implies x1 >= 2, and both bounds must be forwarded to the node LP.
        val problem = intProblem(
            arrayOf(IntDomain(0, 2), IntDomain(0, 2), IntDomain(0, 1), IntDomain(0, 1)),
            Linear(intArrayOf(2, 1), intArrayOf(0, 1), LinearOp.GE, 2),
            Linear(intArrayOf(2, 2), intArrayOf(2, 3), LinearOp.GE, 1),
        ).bake()
        val objective = LinearObjective(intCoefficients = longArrayOf(100L, 0L, 1L, 1L))
        val lpConfig = LpConfig(overrides = mapOf(LpTechnique.CUTS to false))
        val opened = FiniteBnbAdapter.open(
            problem = problem,
            objective = objective,
            params = BacktrackParams(randomSeed = 0L, lpConfig = lpConfig),
            lpConfig = lpConfig,
            solveContext = LpSolveContext.finite(true),
            sink = SolveStatsSink(backend = "bnb"),
            boundSupplier = { 5.0 },
            onLocalIncumbent = { _, _ -> },
            onDualBound = {},
            stop = ExecutionControl.Never,
        )
        val adapter = assertIs<FiniteBnbAdapter.OpenOutcome.Ready>(opened).adapter
        adapter.use {
            val root = BnbNode(
                id = 0L,
                parent = null,
                depth = 0,
                boundChanges = emptyList(),
                localRows = emptyList(),
                dualBound = Double.NEGATIVE_INFINITY,
                exactDualBound = null,
                warmBasis = null,
                branchColumn = -1,
                branchUpper = false,
                branchFraction = Double.NaN,
                parentLpObjective = Double.NEGATIVE_INFINITY,
                estimate = Double.NEGATIVE_INFINITY,
            )
            assertIs<BnbPropagationOutcome.Consistent>(it.syncToNode(root, ExecutionControl.Never))
            val lp = assertIs<BnbNodeLpResult.Optimal>(it.solveNodeLp(root, null, ExecutionControl.Never))
            val rcOutcome = assertIs<BnbPropagationOutcome.Consistent>(
                it.applyReducedCostFixing(root, lp, cutoff = 5.0, ExecutionControl.Never),
            )
            assertEquals(2L, it.session.intDomain(1).min, "expected CP propagation to fix x1 = 2")
            assertEquals(2L, it.session.intDomain(1).max, "expected CP propagation to fix x1 = 2")
            assertEquals(2, rcOutcome.boundChanges.size, "expected both RC-fixed x0 and CP-propagated x1")
            // Verify the LP working model received both the RC fixing and the CP-propagated bound.
            val working = assertNotNull(it.driver.solver.state.ownerWorkingModel())
            for (change in rcOutcome.boundChanges) {
                assertTrue(working.fixed(change.column), "expected column ${change.column} fixed in node LP")
            }
        }
    }

    @Test
    fun `large non exact objective constant never rounds dual bound up or falsely prunes`() {
        // Constant 2^53 + 3 rounds UP to 2^53 + 4 in binary64.
        // Model: 2*x0 + 2*x1 >= 1 (x0, x1 in {0, 1}), min 1*x0 + 1*x1 + (2^53 + 3).
        // True optimum is (2^53 + 4). Without downward rounding / rounding margin, dual bound or RC gap
        // could overshoot by 1 ULP and falsely prune the feasible optimum.
        val bigConstant = (1L shl 53) + 3L
        val problem = intProblem(
            Array(2) { IntDomain(0, 1) },
            Linear(intArrayOf(2, 2), intArrayOf(0, 1), LinearOp.GE, 1),
        ).bake()
        val objective = LinearObjective(intCoefficients = longArrayOf(1L, 1L), constant = bigConstant)
        val lpConfig = LpConfig(overrides = mapOf(LpTechnique.CUTS to false))
        FiniteBnbSearch(
            problem = problem,
            objective = objective,
            params = BacktrackParams(randomSeed = 0L, lpConfig = lpConfig),
            lpConfig = lpConfig,
            solveContext = LpSolveContext.finite(true),
            readExternalBound = { (bigConstant + 1L).toDouble() },
            bnbConfig = BnbConfig(rootCutRounds = false),
        ).use { search ->
            val opt = assertIs<MinimizeResult.Optimal>(
                search.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {},
            )
            assertEquals((bigConstant + 1L).toDouble(), opt.objective, 0.0)
        }
    }

    @Test
    fun `strong branching probes and subsequent child plunge preserve valid bounds and lp optima`() {
        val problem = fractionalCutProblem()
        val objective = fractionalCutObjective()
        val lpConfig = LpConfig(overrides = mapOf(LpTechnique.CUTS to false))
        val opened = FiniteBnbAdapter.open(
            problem = problem,
            objective = objective,
            params = BacktrackParams(randomSeed = 0L, lpConfig = lpConfig),
            lpConfig = lpConfig,
            solveContext = LpSolveContext.finite(true),
            sink = SolveStatsSink(backend = "bnb"),
            boundSupplier = { Double.POSITIVE_INFINITY },
            onLocalIncumbent = { _, _ -> },
            onDualBound = {},
            stop = ExecutionControl.Never,
        )
        val adapter = assertIs<FiniteBnbAdapter.OpenOutcome.Ready>(opened).adapter
        adapter.use {
            val root = BnbNode(
                id = 0L,
                parent = null,
                depth = 0,
                boundChanges = emptyList(),
                localRows = emptyList(),
                dualBound = Double.NEGATIVE_INFINITY,
                exactDualBound = null,
                warmBasis = null,
                branchColumn = -1,
                branchUpper = false,
                branchFraction = Double.NaN,
                parentLpObjective = Double.NEGATIVE_INFINITY,
                estimate = Double.NEGATIVE_INFINITY,
            )
            assertIs<BnbPropagationOutcome.Consistent>(it.syncToNode(root, ExecutionControl.Never))
            val lp = assertIs<BnbNodeLpResult.Optimal>(it.solveNodeLp(root, null, ExecutionControl.Never))
            var downZeroEstimate = Double.NaN
            for (col in 0 until 3) {
                val probe = assertNotNull(
                    it.probeColumn(root, lp, col, 0L, iterationLimit = 50, ExecutionControl.Never),
                    "expected probe on column $col to succeed",
                )
                val downObj = assertNotNull(probe.down.objective, "expected finite down objective for col $col")
                val upObj = assertNotNull(probe.up.objective, "expected finite up objective for col $col")
                assertTrue(downObj >= lp.objective - 1e-6, "probe down bound must not fall below parent LP")
                assertTrue(upObj >= lp.objective - 1e-6, "probe up bound must not fall below parent LP")
                if (col == 0) downZeroEstimate = downObj
            }
            val child = BnbNode(
                id = 1L,
                parent = root,
                depth = 1,
                boundChanges = listOf(
                    BnbBoundChange(0, upper = true, com.eignex.klause.lp.engine.ExactLpNumber.of(0L)),
                ),
                localRows = emptyList(),
                dualBound = lp.certifiedBound,
                exactDualBound = null,
                warmBasis = lp.basis,
                branchColumn = 0,
                branchUpper = true,
                branchFraction = 0.5,
                parentLpObjective = lp.objective,
                estimate = lp.certifiedBound,
            )
            assertIs<BnbPropagationOutcome.Consistent>(it.syncToNode(child, ExecutionControl.Never))
            val childLp = assertIs<BnbNodeLpResult.Optimal>(it.solveNodeLp(child, lp.basis, ExecutionControl.Never))
            assertEquals(downZeroEstimate, childLp.objective, 1e-5)
            assertTrue(childLp.primal[0] <= 1e-6, "expected child plunge to respect x0 <= 0")
        }
    }

    @Test
    fun `root cuts defer to next slice instead of aborting permanently when slice expires`() {
        val problem = fractionalCutProblem()
        val objective = fractionalCutObjective()
        val lpConfig = LpConfig(LpEmphasis.AGGRESSIVE)
        val opened = FiniteBnbAdapter.open(
            problem = problem,
            objective = objective,
            params = BacktrackParams(randomSeed = 0L, lpConfig = lpConfig),
            lpConfig = lpConfig,
            solveContext = LpSolveContext.finite(true),
            sink = SolveStatsSink(backend = "bnb"),
            boundSupplier = { Double.POSITIVE_INFINITY },
            onLocalIncumbent = { _, _ -> },
            onDualBound = {},
            stop = ExecutionControl.Never,
        )
        val adapter = assertIs<FiniteBnbAdapter.OpenOutcome.Ready>(opened).adapter
        adapter.use {
            val root = BnbNode(
                id = 0L,
                parent = null,
                depth = 0,
                boundChanges = emptyList(),
                localRows = emptyList(),
                dualBound = Double.NEGATIVE_INFINITY,
                exactDualBound = null,
                warmBasis = null,
                branchColumn = -1,
                branchUpper = false,
                branchFraction = Double.NaN,
                parentLpObjective = Double.NEGATIVE_INFINITY,
                estimate = Double.NEGATIVE_INFINITY,
            )
            assertIs<BnbPropagationOutcome.Consistent>(it.syncToNode(root, ExecutionControl.Never))
            val lp = assertIs<BnbNodeLpResult.Optimal>(it.solveNodeLp(root, null, ExecutionControl.Never))

            // Slice 1 arrives at separateRootCuts with an already-expired slice stop -> defers once (paused).
            val expiredSlice = ExecutionControl { true }
            val deferred = assertIs<BnbNodeLpResult.Indeterminate>(it.separateRootCuts(root, lp, expiredSlice))
            assertTrue(deferred.paused, "expected root cuts to pause for next slice when slice budget expired")

            // Slice 2 runs with fresh budget -> deferred root cuts strictly tighten the root LP bound.
            val tightened = assertIs<BnbNodeLpResult.Optimal>(it.separateRootCuts(root, lp, ExecutionControl.Never))
            assertTrue(
                tightened.objective > lp.objective + 1e-6,
                "expected deferred root cuts to tighten root LP bound above ${lp.objective}, " +
                    "got ${tightened.objective}",
            )
        }
    }

    @Test
    fun `direct rounding alone declines rounding resistant fractional root mip`() {
        val problem = Problem.of(
            numBoolVars = 0,
            numIntVars = 5,
            intDomains = Array(5) { IntDomain(0, 1) },
            factors = listOf(
                Linear.real(intArrayOf(0), doubleArrayOf(10.0), intArrayOf(0), doubleArrayOf(-10.0), LinearOp.LE, 2.0),
                Linear.real(intArrayOf(1), doubleArrayOf(10.0), intArrayOf(0), doubleArrayOf(-10.0), LinearOp.LE, 2.0),
                Linear.real(intArrayOf(2), doubleArrayOf(10.0), intArrayOf(0), doubleArrayOf(-10.0), LinearOp.LE, 2.0),
                Linear.real(intArrayOf(3), doubleArrayOf(10.0), intArrayOf(0), doubleArrayOf(-10.0), LinearOp.LE, 2.0),
                Linear.real(intArrayOf(4), doubleArrayOf(10.0), intArrayOf(0), doubleArrayOf(-10.0), LinearOp.LE, 2.0),
                Linear.real(
                    intArrayOf(0, 1, 2, 3, 4), doubleArrayOf(10.0, 10.0, 10.0, 10.0, 10.0),
                    intArrayOf(0), doubleArrayOf(-10.0), LinearOp.GE, 12.0,
                ),
                Linear.real(
                    intArrayOf(0, 1, 2, 3, 4), doubleArrayOf(10.0, 10.0, 10.0, 10.0, 10.0),
                    intArrayOf(0), doubleArrayOf(10.0), LinearOp.LE, 38.0,
                ),
            ),
            numRealVars = 1,
            realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(1.0),
        ).bake()
        val objective = LinearObjective(
            intCoefficients = longArrayOf(1L, 1L, 1L, 1L, 1L),
            realCoefficients = doubleArrayOf(20.0),
        )
        val lpConfig = LpConfig(overrides = mapOf(LpTechnique.CUTS to false))
        val params = BacktrackParams(
            randomSeed = 0L,
            lpConfig = lpConfig,
            toleranceCheck = { s ->
                val y = s.reals[0]
                val sum = s.ints.sum().toDouble()
                y in -1e-6..1.0 + 1e-6 && s.ints.all { 10.0 * it - 10.0 * y <= 2.0 + 1e-6 } &&
                    10.0 * sum - 10.0 * y >= 12.0 - 1e-6 && 10.0 * sum + 10.0 * y <= 38.0 + 1e-6
            },
        )
        val opened = FiniteBnbAdapter.open(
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
            primalTuning = LpPrimalTuning(divingMaxSteps = 0, pumpRounds = 0),
        )
        val adapter = assertIs<FiniteBnbAdapter.OpenOutcome.Ready>(opened).adapter
        adapter.use {
            val root = BnbNode(
                id = 0L, parent = null, depth = 0, boundChanges = emptyList(), localRows = emptyList(),
                dualBound = Double.NEGATIVE_INFINITY, exactDualBound = null, warmBasis = null,
                branchColumn = -1, branchUpper = false, branchFraction = Double.NaN,
                parentLpObjective = Double.NEGATIVE_INFINITY, estimate = Double.NEGATIVE_INFINITY,
            )
            assertIs<BnbPropagationOutcome.Consistent>(it.syncToNode(root, ExecutionControl.Never))
            val lp = assertIs<BnbNodeLpResult.Optimal>(it.solveNodeLp(root, null, ExecutionControl.Never))
            assertIs<BnbIncumbentCheck.NeedsBranching>(it.checkPrimalPoint(root, lp, ExecutionControl.Never))
        }
    }

    @Test
    fun `root LP diving recovers feasible witness on rounding resistant fractional mip`() {
        val problem = Problem.of(
            numBoolVars = 0,
            numIntVars = 5,
            intDomains = Array(5) { IntDomain(0, 1) },
            factors = listOf(
                Linear.real(intArrayOf(0), doubleArrayOf(10.0), intArrayOf(0), doubleArrayOf(-10.0), LinearOp.LE, 2.0),
                Linear.real(intArrayOf(1), doubleArrayOf(10.0), intArrayOf(0), doubleArrayOf(-10.0), LinearOp.LE, 2.0),
                Linear.real(intArrayOf(2), doubleArrayOf(10.0), intArrayOf(0), doubleArrayOf(-10.0), LinearOp.LE, 2.0),
                Linear.real(intArrayOf(3), doubleArrayOf(10.0), intArrayOf(0), doubleArrayOf(-10.0), LinearOp.LE, 2.0),
                Linear.real(intArrayOf(4), doubleArrayOf(10.0), intArrayOf(0), doubleArrayOf(-10.0), LinearOp.LE, 2.0),
                Linear.real(
                    intArrayOf(0, 1, 2, 3, 4), doubleArrayOf(10.0, 10.0, 10.0, 10.0, 10.0),
                    intArrayOf(0), doubleArrayOf(-10.0), LinearOp.GE, 12.0,
                ),
                Linear.real(
                    intArrayOf(0, 1, 2, 3, 4), doubleArrayOf(10.0, 10.0, 10.0, 10.0, 10.0),
                    intArrayOf(0), doubleArrayOf(10.0), LinearOp.LE, 38.0,
                ),
            ),
            numRealVars = 1,
            realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(1.0),
        ).bake()
        val objective = LinearObjective(
            intCoefficients = longArrayOf(1L, 1L, 1L, 1L, 1L),
            realCoefficients = doubleArrayOf(20.0),
        )
        val feasibleCheck: (Sample) -> Boolean = { s ->
            val y = s.reals[0]
            val sum = s.ints.sum().toDouble()
            y in -1e-6..1.0 + 1e-6 && s.ints.all { 10.0 * it - 10.0 * y <= 2.0 + 1e-6 } &&
                10.0 * sum - 10.0 * y >= 12.0 - 1e-6 && 10.0 * sum + 10.0 * y <= 38.0 + 1e-6
        }
        val lpConfig = LpConfig(overrides = mapOf(LpTechnique.CUTS to false))
        val params = BacktrackParams(randomSeed = 0L, lpConfig = lpConfig, toleranceCheck = feasibleCheck)
        val opened = FiniteBnbAdapter.open(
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
            primalTuning = LpPrimalTuning(divingMaxSteps = 8, pumpRounds = 0),
        )
        val adapter = assertIs<FiniteBnbAdapter.OpenOutcome.Ready>(opened).adapter
        adapter.use {
            val root = BnbNode(
                id = 0L, parent = null, depth = 0, boundChanges = emptyList(), localRows = emptyList(),
                dualBound = Double.NEGATIVE_INFINITY, exactDualBound = null, warmBasis = null,
                branchColumn = -1, branchUpper = false, branchFraction = Double.NaN,
                parentLpObjective = Double.NEGATIVE_INFINITY, estimate = Double.NEGATIVE_INFINITY,
            )
            assertIs<BnbPropagationOutcome.Consistent>(it.syncToNode(root, ExecutionControl.Never))
            val lp = assertIs<BnbNodeLpResult.Optimal>(it.solveNodeLp(root, null, ExecutionControl.Never))
            val diveCheck = assertIs<BnbIncumbentCheck.Feasible>(it.checkPrimalPoint(root, lp, ExecutionControl.Never))
            val diveSample = assertIs<Sample>(diveCheck.witness)
            assertTrue(feasibleCheck(diveSample))
            assertTrue(diveSample.ints.sum() in 2L..3L)
        }
    }

    @Test
    fun `root feasibility pump recovers feasible witness when diving is disabled`() {
        val problem = Problem.of(
            numBoolVars = 0,
            numIntVars = 5,
            intDomains = Array(5) { IntDomain(0, 1) },
            factors = listOf(
                Linear.real(intArrayOf(0), doubleArrayOf(10.0), intArrayOf(0), doubleArrayOf(-10.0), LinearOp.LE, 2.0),
                Linear.real(intArrayOf(1), doubleArrayOf(10.0), intArrayOf(0), doubleArrayOf(-10.0), LinearOp.LE, 2.0),
                Linear.real(intArrayOf(2), doubleArrayOf(10.0), intArrayOf(0), doubleArrayOf(-10.0), LinearOp.LE, 2.0),
                Linear.real(intArrayOf(3), doubleArrayOf(10.0), intArrayOf(0), doubleArrayOf(-10.0), LinearOp.LE, 2.0),
                Linear.real(intArrayOf(4), doubleArrayOf(10.0), intArrayOf(0), doubleArrayOf(-10.0), LinearOp.LE, 2.0),
                Linear.real(
                    intArrayOf(0, 1, 2, 3, 4), doubleArrayOf(10.0, 10.0, 10.0, 10.0, 10.0),
                    intArrayOf(0), doubleArrayOf(-10.0), LinearOp.GE, 12.0,
                ),
                Linear.real(
                    intArrayOf(0, 1, 2, 3, 4), doubleArrayOf(10.0, 10.0, 10.0, 10.0, 10.0),
                    intArrayOf(0), doubleArrayOf(10.0), LinearOp.LE, 38.0,
                ),
            ),
            numRealVars = 1,
            realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(1.0),
        ).bake()
        val objective = LinearObjective(
            intCoefficients = longArrayOf(1L, 1L, 1L, 1L, 1L),
            realCoefficients = doubleArrayOf(20.0),
        )
        val feasibleCheck: (Sample) -> Boolean = { s ->
            val y = s.reals[0]
            val sum = s.ints.sum().toDouble()
            y in -1e-6..1.0 + 1e-6 && s.ints.all { 10.0 * it - 10.0 * y <= 2.0 + 1e-6 } &&
                10.0 * sum - 10.0 * y >= 12.0 - 1e-6 && 10.0 * sum + 10.0 * y <= 38.0 + 1e-6
        }
        val lpConfig = LpConfig(overrides = mapOf(LpTechnique.CUTS to false))
        val params = BacktrackParams(randomSeed = 0L, lpConfig = lpConfig, toleranceCheck = feasibleCheck)
        val opened = FiniteBnbAdapter.open(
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
            primalTuning = LpPrimalTuning(divingMaxSteps = 0, pumpRounds = 8),
        )
        val adapter = assertIs<FiniteBnbAdapter.OpenOutcome.Ready>(opened).adapter
        adapter.use {
            val root = BnbNode(
                id = 0L, parent = null, depth = 0, boundChanges = emptyList(), localRows = emptyList(),
                dualBound = Double.NEGATIVE_INFINITY, exactDualBound = null, warmBasis = null,
                branchColumn = -1, branchUpper = false, branchFraction = Double.NaN,
                parentLpObjective = Double.NEGATIVE_INFINITY, estimate = Double.NEGATIVE_INFINITY,
            )
            assertIs<BnbPropagationOutcome.Consistent>(it.syncToNode(root, ExecutionControl.Never))
            val lp = assertIs<BnbNodeLpResult.Optimal>(it.solveNodeLp(root, null, ExecutionControl.Never))
            val pumpCheck = assertIs<BnbIncumbentCheck.Feasible>(it.checkPrimalPoint(root, lp, ExecutionControl.Never))
            val pumpSample = assertIs<Sample>(pumpCheck.witness)
            assertTrue(feasibleCheck(pumpSample))
            assertTrue(pumpSample.ints.sum() in 2L..3L)
        }
    }

    @Test
    fun `scoped root primal heuristics unwind cleanly for subsequent child node solves`() {
        val problem = Problem.of(
            numBoolVars = 0,
            numIntVars = 5,
            intDomains = Array(5) { IntDomain(0, 1) },
            factors = listOf(
                Linear.real(intArrayOf(0), doubleArrayOf(10.0), intArrayOf(0), doubleArrayOf(-10.0), LinearOp.LE, 2.0),
                Linear.real(intArrayOf(1), doubleArrayOf(10.0), intArrayOf(0), doubleArrayOf(-10.0), LinearOp.LE, 2.0),
                Linear.real(intArrayOf(2), doubleArrayOf(10.0), intArrayOf(0), doubleArrayOf(-10.0), LinearOp.LE, 2.0),
                Linear.real(intArrayOf(3), doubleArrayOf(10.0), intArrayOf(0), doubleArrayOf(-10.0), LinearOp.LE, 2.0),
                Linear.real(intArrayOf(4), doubleArrayOf(10.0), intArrayOf(0), doubleArrayOf(-10.0), LinearOp.LE, 2.0),
                Linear.real(
                    intArrayOf(0, 1, 2, 3, 4), doubleArrayOf(10.0, 10.0, 10.0, 10.0, 10.0),
                    intArrayOf(0), doubleArrayOf(-10.0), LinearOp.GE, 12.0,
                ),
                Linear.real(
                    intArrayOf(0, 1, 2, 3, 4), doubleArrayOf(10.0, 10.0, 10.0, 10.0, 10.0),
                    intArrayOf(0), doubleArrayOf(10.0), LinearOp.LE, 38.0,
                ),
            ),
            numRealVars = 1,
            realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(1.0),
        ).bake()
        val objective = LinearObjective(
            intCoefficients = longArrayOf(1L, 1L, 1L, 1L, 1L),
            realCoefficients = doubleArrayOf(20.0),
        )
        val lpConfig = LpConfig(overrides = mapOf(LpTechnique.CUTS to false))
        val params = BacktrackParams(
            randomSeed = 0L,
            lpConfig = lpConfig,
            toleranceCheck = { s ->
                val y = s.reals[0]
                val sum = s.ints.sum().toDouble()
                y in -1e-6..1.0 + 1e-6 && s.ints.all { 10.0 * it - 10.0 * y <= 2.0 + 1e-6 } &&
                    10.0 * sum - 10.0 * y >= 12.0 - 1e-6 && 10.0 * sum + 10.0 * y <= 38.0 + 1e-6
            },
        )
        val opened = FiniteBnbAdapter.open(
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
            primalTuning = LpPrimalTuning(divingMaxSteps = 8, pumpRounds = 0),
        )
        val adapter = assertIs<FiniteBnbAdapter.OpenOutcome.Ready>(opened).adapter
        adapter.use {
            val root = BnbNode(
                id = 0L, parent = null, depth = 0, boundChanges = emptyList(), localRows = emptyList(),
                dualBound = Double.NEGATIVE_INFINITY, exactDualBound = null, warmBasis = null,
                branchColumn = -1, branchUpper = false, branchFraction = Double.NaN,
                parentLpObjective = Double.NEGATIVE_INFINITY, estimate = Double.NEGATIVE_INFINITY,
            )
            assertIs<BnbPropagationOutcome.Consistent>(it.syncToNode(root, ExecutionControl.Never))
            val lp = assertIs<BnbNodeLpResult.Optimal>(it.solveNodeLp(root, null, ExecutionControl.Never))
            assertIs<BnbIncumbentCheck.Feasible>(it.checkPrimalPoint(root, lp, ExecutionControl.Never))
            val child = BnbNode(
                id = 1L,
                parent = root,
                depth = 1,
                boundChanges = listOf(
                    BnbBoundChange(0, upper = false, com.eignex.klause.lp.engine.ExactLpNumber.of(1L)),
                ),
                localRows = emptyList(),
                dualBound = lp.certifiedBound,
                exactDualBound = null,
                warmBasis = lp.basis,
                branchColumn = 0,
                branchUpper = false,
                branchFraction = 0.25,
                parentLpObjective = lp.objective,
                estimate = lp.certifiedBound,
            )
            assertIs<BnbPropagationOutcome.Consistent>(it.syncToNode(child, ExecutionControl.Never))
            val childLp = assertIs<BnbNodeLpResult.Optimal>(it.solveNodeLp(child, lp.basis, ExecutionControl.Never))
            assertTrue(childLp.primal[0] >= 1.0 - 1e-6, "expected child solve to respect x0 >= 1")
            assertTrue(childLp.objective >= lp.objective - 1e-6, "expected child LP bound not below root")
        }
    }

    @Test
    fun `root RINS improves standing pooled incumbent on disagreeing neighborhood`() {
        // x0..x4 in [0, 1], y in [0, 1]:
        //   x0 + x1 >= 1, 10*x_i - 10*y <= 3 (i = 2..4), 10*(x2+x3+x4) - 10*y >= 10, 10*(x2+x3+x4) + 10*y <= 27.
        // Root LP has x0=1, x1=0 (agreeing with standing guide (1,0,1,1,0, y=0.7) of cost 125) and x2=x3=x4=0.35.
        // Nearest rounding and guided crossover both yield infeasible (1,0,0,0,0), while RINS fixes x0=1, x1=0
        // and dives on the disagreeing columns to find (1,0,0,1,1, y=0.7) with cost 35.
        val problem = Problem.of(
            numBoolVars = 0,
            numIntVars = 5,
            intDomains = Array(5) { IntDomain(0, 1) },
            factors = listOf(
                Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.GE, 1),
                Linear.real(intArrayOf(2), doubleArrayOf(10.0), intArrayOf(0), doubleArrayOf(-10.0), LinearOp.LE, 3.0),
                Linear.real(intArrayOf(3), doubleArrayOf(10.0), intArrayOf(0), doubleArrayOf(-10.0), LinearOp.LE, 3.0),
                Linear.real(intArrayOf(4), doubleArrayOf(10.0), intArrayOf(0), doubleArrayOf(-10.0), LinearOp.LE, 3.0),
                Linear.real(
                    intArrayOf(2, 3, 4), doubleArrayOf(10.0, 10.0, 10.0),
                    intArrayOf(0), doubleArrayOf(-10.0), LinearOp.GE, 10.0,
                ),
                Linear.real(
                    intArrayOf(2, 3, 4), doubleArrayOf(10.0, 10.0, 10.0),
                    intArrayOf(0), doubleArrayOf(10.0), LinearOp.LE, 27.0,
                ),
            ),
            numRealVars = 1,
            realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(1.0),
        ).bake()
        val objective = LinearObjective(
            intCoefficients = longArrayOf(1L, 50L, 100L, 10L, 10L),
            realCoefficients = doubleArrayOf(20.0),
        )
        val checkFeasible: (Sample) -> Boolean = { s ->
            val y = s.reals[0]
            val subSum = (s.ints[2] + s.ints[3] + s.ints[4]).toDouble()
            y in -1e-6..1.0 + 1e-6 &&
                s.ints[0] + s.ints[1] >= 1L &&
                10.0 * s.ints[2] - 10.0 * y <= 3.0 + 1e-6 &&
                10.0 * s.ints[3] - 10.0 * y <= 3.0 + 1e-6 &&
                10.0 * s.ints[4] - 10.0 * y <= 3.0 + 1e-6 &&
                10.0 * subSum - 10.0 * y >= 10.0 - 1e-6 &&
                10.0 * subSum + 10.0 * y <= 27.0 + 1e-6
        }
        val pool = IncumbentExchange.minimizing<Sample>()
        val standing = Sample(BooleanArray(0), longArrayOf(1L, 0L, 1L, 1L, 0L), doubleArrayOf(0.7))
        assertTrue(checkFeasible(standing))
        pool.offer(standing, 125.0)

        val lpConfig = LpConfig(overrides = mapOf(LpTechnique.CUTS to false))
        val params = BacktrackParams(
            randomSeed = 0L,
            lpConfig = lpConfig,
            pooledIncumbents = pool,
            toleranceCheck = checkFeasible,
        )
        val opened = FiniteBnbAdapter.open(
            problem = problem,
            objective = objective,
            params = params,
            lpConfig = lpConfig,
            solveContext = LpSolveContext.finite(true),
            sink = SolveStatsSink(backend = "bnb"),
            boundSupplier = { 125.0 },
            onLocalIncumbent = { _, _ -> },
            onDualBound = {},
            stop = ExecutionControl.Never,
            primalTuning = LpPrimalTuning(divingMaxSteps = 4, pumpRounds = 0),
        )
        val adapter = assertIs<FiniteBnbAdapter.OpenOutcome.Ready>(opened).adapter
        adapter.use {
            val root = BnbNode(
                id = 0L, parent = null, depth = 0, boundChanges = emptyList(), localRows = emptyList(),
                dualBound = Double.NEGATIVE_INFINITY, exactDualBound = null, warmBasis = null,
                branchColumn = -1, branchUpper = false, branchFraction = Double.NaN,
                parentLpObjective = Double.NEGATIVE_INFINITY, estimate = Double.NEGATIVE_INFINITY,
            )
            assertIs<BnbPropagationOutcome.Consistent>(it.syncToNode(root, ExecutionControl.Never))
            val lp = assertIs<BnbNodeLpResult.Optimal>(it.solveNodeLp(root, null, ExecutionControl.Never))
            val improved = assertIs<BnbIncumbentCheck.Feasible>(it.checkPrimalPoint(root, lp, ExecutionControl.Never))
            val witness = assertIs<Sample>(improved.witness)
            assertTrue(checkFeasible(witness))
            assertTrue(
                improved.objective < 125.0 - 1e-5,
                "expected RINS to improve standing incumbent below 125.0, got ${improved.objective}",
            )
            assertEquals(listOf(1L, 0L, 0L, 1L, 1L), witness.ints.toList())
        }
    }

    @Test
    fun `feasibility only search finds verified witness on linear mip in exact and numerical modes`() {
        val problem = Problem.of(
            numBoolVars = 0,
            numIntVars = 3,
            intDomains = Array(3) { IntDomain(0, 3) },
            factors = listOf(
                Linear.real(
                    intArrayOf(0, 1, 2), doubleArrayOf(2.0, 2.0, 2.0),
                    intArrayOf(0), doubleArrayOf(-1.0), LinearOp.GE, 3.0,
                ),
                Linear.real(
                    intArrayOf(0, 1, 2), doubleArrayOf(1.0, 2.0, 3.0),
                    intArrayOf(0), doubleArrayOf(1.0), LinearOp.LE, 6.0,
                ),
                Linear(intArrayOf(1, -1), intArrayOf(0, 1), LinearOp.GE, 1),
            ),
            numRealVars = 1,
            realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(2.0),
        ).bake()
        val checkFeasible: (Sample) -> Boolean = { s ->
            val y = s.reals[0]
            y in -1e-6..2.0 + 1e-6 &&
                2.0 * (s.ints[0] + s.ints[1] + s.ints[2]) - y >= 3.0 - 1e-6 &&
                s.ints[0] + 2.0 * s.ints[1] + 3.0 * s.ints[2] + y <= 6.0 + 1e-6 &&
                s.ints[0] - s.ints[1] >= 1L
        }

        for (numerical in listOf(false, true)) {
            val lpConfig = LpConfig(emphasis = LpEmphasis.DEFAULT)
            val search = FiniteBnbSearch(
                problem = problem,
                objective = null,
                params = BacktrackParams(
                    randomSeed = 0L,
                    lpConfig = lpConfig,
                    toleranceCheck = if (numerical) checkFeasible else null,
                ),
                lpConfig = lpConfig,
                solveContext = LpSolveContext.finite(numerical),
            )
            val result = FiniteBnbSolve(search).use { solve ->
                var polls = 0
                val clock = ExecutionControl { ++polls > 20_000 }
                var done: SolveResult? = null
                while (done == null && !clock()) {
                    done = solve.runSlice(clock, Long.MAX_VALUE, 2L)
                }
                done
            }
            val sat = assertIs<SolveResult.Sat>(result)
            assertEquals("bnb", sat.stats.run.backend)
            assertTrue(checkFeasible(sat.assignment))
        }
    }

    @Test
    fun `feasibility only search proves infeasibility via root cuts and Farkas conflict learning`() {
        // 2*x0 + 2*x1 + 2*x2 == 3 over x_i in [0, 1] is LP-feasible (x = 0.5) and integer-infeasible.
        val problem = intProblem(
            Array(3) { IntDomain(0, 1) },
            Linear(intArrayOf(2, 2, 2), intArrayOf(0, 1, 2), LinearOp.EQ, 3),
        ).bake()

        for (numerical in listOf(false, true)) {
            for (cuts in listOf(true, false)) {
                val clausePool = SharedClausePool()
                val cutPool = SharedCutPool()
                val lpConfig = LpConfig(
                    emphasis = LpEmphasis.DEFAULT,
                    overrides = mapOf(LpTechnique.CUTS to cuts),
                )
                val params = BacktrackParams(
                    randomSeed = 0L,
                    lpConfig = lpConfig,
                    clauseExchange = PoolClauseExchange(clausePool, origin = 0),
                    cutExchange = PoolCutExchange(cutPool, origin = 0),
                )
                val search = FiniteBnbSearch(
                    problem = problem,
                    objective = null,
                    params = params,
                    lpConfig = lpConfig,
                    solveContext = LpSolveContext.finite(numerical),
                )
                val result = FiniteBnbSolve(search).use { solve ->
                    solve.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L)
                }
                val unsat = assertIs<SolveResult.Unsat>(result)
                assertEquals("bnb", unsat.stats.run.backend)
                if (!cuts) {
                    assertTrue(
                        clausePool.drainSince(0).clauses.isNotEmpty(),
                        "expected Farkas conflict learning in numerical=$numerical",
                    )
                }
            }
        }
    }

    @Test
    fun `feasibility only search publishes Farkas clauses after importing peer clauses`() {
        // Bool b0 with b0 in {false, true} (peer pins b0 = true) and integer x0..x2 in [0, 1] with
        // 2*x0 + 2*x1 + 2*x2 == 3. Without an objective, peer clauses are unconditional so Farkas
        // clauses derived after importing b0 stay global and publish to SharedClausePool.
        val problem = Problem.of(
            numBoolVars = 1,
            numIntVars = 3,
            intDomains = Array(3) { IntDomain(0, 1) },
            factors = listOf(
                Linear(intArrayOf(2, 2, 2), intArrayOf(0, 1, 2), LinearOp.EQ, 3),
                Clause(intArrayOf(Lit.make(0, true), Lit.make(0, false))),
            ),
        ).bake()
        val clausePool = SharedClausePool()
        clausePool.publish(listOf(SharedClause(intArrayOf(Lit.make(0, true)), LongArray(0), 1)), origin = 1)
        val initialCount = clausePool.drainSince(0).clauses.size
        val lpConfig = LpConfig(overrides = mapOf(LpTechnique.CUTS to false))
        val params = BacktrackParams(
            randomSeed = 0L,
            lpConfig = lpConfig,
            clauseExchange = PoolClauseExchange(clausePool, origin = 0),
        )
        val search = FiniteBnbSearch(
            problem = problem,
            objective = null,
            params = params,
            lpConfig = lpConfig,
            solveContext = LpSolveContext.finite(true),
        )
        val result = FiniteBnbSolve(search).use { solve ->
            var polls = 0
            val clock = ExecutionControl { ++polls > 20_000 }
            var done: SolveResult? = null
            while (done == null && !clock()) {
                done = solve.runSlice(clock, Long.MAX_VALUE, 1L)
            }
            done
        }
        assertIs<SolveResult.Unsat>(result)
        assertTrue(
            clausePool.drainSince(0).clauses.size > initialCount,
            "expected unconditional Farkas clause publication in CSP mode",
        )
    }

    @Test
    fun `feasibility only search isolates assumption scoped infeasibility from shared pools`() {
        // x0 + x1 >= 1 with x0, x1 in [0, 1], y in [0, 10], y <= 1, and b0 -> (2*x0 + 2*x1 - y <= 0):
        // feasible with b0 = false, infeasible under assumption x0 = 1, b0 = true.
        val problem = Problem.of(
            numBoolVars = 1,
            numIntVars = 2,
            intDomains = Array(2) { IntDomain(0, 1) },
            factors = listOf(
                Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.GE, 1),
                Linear.real(
                    intArrayOf(0, 1), doubleArrayOf(2.0, 2.0),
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
        val clausePool = SharedClausePool()
        val cutPool = SharedCutPool()
        val lpConfig = LpConfig(emphasis = LpEmphasis.DEFAULT)
        val params = BacktrackParams(
            randomSeed = 0L,
            lpConfig = lpConfig,
            assumptions = Assumptions(bools = mapOf(0 to true)),
            clauseExchange = PoolClauseExchange(clausePool, origin = 0),
            cutExchange = PoolCutExchange(cutPool, origin = 0),
        )
        val search = FiniteBnbSearch(
            problem = problem,
            objective = null,
            params = params,
            lpConfig = lpConfig,
            solveContext = LpSolveContext.finite(false),
        )
        val result = FiniteBnbSolve(search).use { solve ->
            solve.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L)
        }
        assertIs<SolveResult.Unsat>(result)
        assertTrue(clausePool.drainSince(0).clauses.isEmpty())
        assertTrue(cutPool.drainSince(0).cuts.isEmpty())
    }

    @Test
    fun `in root restart runs root probing and cuts to tighten dual bound and fix variables`() {
        // 2*x0 - y <= 0, y <= 1, 2*x1 + 2*x2 <= 3, min -2*x0 - 2*x1 - 2*x2 over x_i in [0, 1], y in [0, 10].
        // Root LP gives x0=0.5, x1=1, x2=0.5 (bound -4.0). Probing x0 >= 1 at level 0 detects LP infeasibility
        // (2 - y <= 0, y <= 1), fixing x0 = 0 at root and cutting 2*x1 + 2*x2 <= 3 to tighten the bound to -2.0.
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
        val lpConfig = LpConfig(LpEmphasis.DEFAULT)
        val params = BacktrackParams(
            randomSeed = 0L,
            lpConfig = lpConfig,
            toleranceCheck = { s ->
                val y = s.reals[0]
                y in -1e-6..1.0 + 1e-6 && 2.0 * s.ints[0] - y <= 1e-6 && 2L * s.ints[1] + 2L * s.ints[2] <= 3L
            },
        )
        val opened = FiniteBnbAdapter.open(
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
        )
        val adapter = assertIs<FiniteBnbAdapter.OpenOutcome.Ready>(opened).adapter
        adapter.use {
            BnbEngine(it, BnbConfig(rootCutRounds = false)).use { engine ->
                // Process root node (no root cuts yet -> root LP bound is -4.0 and branches on x0/x2).
                val paused = engine.runSlice(ExecutionControl.Never, Long.MAX_VALUE, sliceNodes = 1L)
                assertNull(paused)
                val boundBefore = engine.globalDualBound
                assertTrue(boundBefore <= -3.5, "expected initial root bound near -4.0, got $boundBefore")

                // Trigger a full in-root restart: probes x0 -> fixes x0 = 0 at level 0 and runs root cuts.
                engine.restart(ExecutionControl.Never)
                assertEquals(0L, it.session.intDomain(0).max, "expected root probing to fix x0 = 0")
                assertTrue(
                    engine.globalDualBound > boundBefore + 0.5,
                    "expected in-root restart to raise globalDualBound from $boundBefore to ${engine.globalDualBound}",
                )

                val opt = assertIs<BnbTerminal.Optimal>(engine.run(ExecutionControl.Never))
                assertEquals(-2.0, opt.objective, 1e-6)
            }
        }
    }

    @Test
    fun `standalone in root restart below root pops cp trail before probing`() {
        // Same problem without any shared pools or learned clauses: stepping to a depth-1 child leaves
        // session at level > 0, and explicit restart() must still pop CP to root and probe x0 = 0.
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
        val lpConfig = LpConfig(overrides = mapOf(LpTechnique.CUTS to false))
        val params = BacktrackParams(
            randomSeed = 0L,
            lpConfig = lpConfig,
            toleranceCheck = { s ->
                val y = s.reals[0]
                y in -1e-6..1.0 + 1e-6 && 2.0 * s.ints[0] - y <= 1e-6 && 2L * s.ints[1] + 2L * s.ints[2] <= 3L
            },
        )
        val opened = FiniteBnbAdapter.open(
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
        )
        val adapter = assertIs<FiniteBnbAdapter.OpenOutcome.Ready>(opened).adapter
        adapter.use {
            BnbEngine(it, BnbConfig(rootCutRounds = false, inRootRestarts = false)).use { engine ->
                // Advance 2 nodes so session sits at a depth-1 branch below root with no shared pools wired.
                engine.runSlice(ExecutionControl.Never, Long.MAX_VALUE, sliceNodes = 2L)
                engine.restart(ExecutionControl.Never)
                assertEquals(0L, it.session.intDomain(0).max, "expected standalone restart to pop CP and fix x0 = 0")
            }
        }
    }

    @Test
    fun `in root restart in exact mode keeps exact optimality without float probe fixings`() {
        val problem = fractionalCutProblem()
        val objective = fractionalCutObjective()
        val lpConfig = LpConfig(LpEmphasis.DEFAULT)
        val tuning = BnbTuning.DEFAULT.copy(inRootRestartMinNodes = 2L, inRootRestartMaxCount = 2)
        FiniteBnbSearch(
            problem = problem,
            objective = objective,
            params = BacktrackParams(randomSeed = 0L, lpConfig = lpConfig),
            lpConfig = lpConfig,
            solveContext = LpSolveContext.finite(false),
            readExternalBound = { Double.POSITIVE_INFINITY },
            bnbConfig = BnbConfig(rootCutRounds = false, inRootRestarts = true, tuning = tuning),
        ).use { search ->
            val opt = assertIs<MinimizeResult.Optimal>(
                search.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {},
            )
            assertEquals(-2.0, opt.objective, 1e-6)
        }
    }

    @Test
    fun `two finite bnb searches sharing one SharedBnbTrees registry cooperatively close mip`() {
        val problem = fractionalCutProblem()
        val objective = fractionalCutObjective()
        val registry = SharedBnbTrees()
        val lpConfig = LpConfig(overrides = mapOf(LpTechnique.CUTS to false))
        val bnbConfig = BnbConfig(rootCutRounds = false, plungeLimit = 1)

        val workerA = FiniteBnbSearch(
            problem = problem,
            objective = objective,
            params = BacktrackParams(randomSeed = 1L, lpConfig = lpConfig),
            lpConfig = lpConfig,
            solveContext = LpSolveContext.finite(true),
            readExternalBound = { Double.POSITIVE_INFINITY },
            bnbConfig = bnbConfig,
            sharedBnbTrees = registry,
        )
        val workerB = FiniteBnbSearch(
            problem = problem,
            objective = objective,
            params = BacktrackParams(randomSeed = 2L, lpConfig = lpConfig),
            lpConfig = lpConfig,
            solveContext = LpSolveContext.finite(true),
            readExternalBound = { Double.POSITIVE_INFINITY },
            bnbConfig = bnbConfig,
            sharedBnbTrees = registry,
        )
        workerA.use { a ->
            workerB.use { b ->
                var polls = 0
                val clock = ExecutionControl { ++polls > 20_000 }
                var doneA: MinimizeResult? = null
                var doneB: MinimizeResult? = null
                while (doneA == null && doneB == null && !clock()) {
                    doneA = a.runSlice(clock, Long.MAX_VALUE, 1L) {}
                    if (doneA == null) {
                        doneB = b.runSlice(clock, Long.MAX_VALUE, 1L) {}
                    }
                }
                val settled = doneA ?: doneB
                val opt = assertIs<MinimizeResult.Optimal>(settled)
                assertEquals(-2.0, opt.objective, 1e-6)
            }
        }
    }

    @Test
    fun `tree node cuts tighten child nodes without leaking local cuts across sibling branches`() {
        // Branching on x0 splits into two subproblems; child x0 = 0 exposes 2*x1 + 2*x2 <= 3 (tightened by
        // local cut x1 + x2 <= 1) while sibling x0 = 1 allows x1 + x2 = 2 via 2*x1 + 2*x2 - 2*x0 <= 3.
        val problem = intProblem(
            Array(3) { IntDomain(0, 1) },
            Linear(intArrayOf(-2, 2, 2), intArrayOf(0, 1, 2), LinearOp.LE, 3),
        ).bake()
        val objective = LinearObjective(intCoefficients = longArrayOf(5L, -2L, -2L))
        val lpConfig = LpConfig(LpEmphasis.DEFAULT)
        val bnbConfig = BnbConfig(
            rootCutRounds = false,
            tuning = BnbTuning(nodeCutMaxDepth = 4, nodeCutFullDepth = 2, nodeCutCadence = 1L, nodeCutMaxCuts = 4),
        )
        FiniteBnbSearch(
            problem = problem,
            objective = objective,
            params = BacktrackParams(randomSeed = 0L, lpConfig = lpConfig),
            lpConfig = lpConfig,
            solveContext = LpSolveContext.finite(true),
            readExternalBound = { Double.POSITIVE_INFINITY },
            bnbConfig = bnbConfig,
        ).use { search ->
            val opt = assertIs<MinimizeResult.Optimal>(
                search.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {},
            )
            // Optimum is x0 = 0, x1 = 1, x2 = 0 (or x1 = 0, x2 = 1) with objective -2.
            assertEquals(-2.0, opt.objective, 1e-6)
        }
    }

    @Test
    fun `pure continuous lp finds optimal witness in numerical and exact modes`() {
        val problem = Problem.of(
            numBoolVars = 0,
            numIntVars = 0,
            intDomains = emptyArray(),
            factors = listOf(
                Linear.real(
                    intArrayOf(), doubleArrayOf(),
                    intArrayOf(0, 1, 2), doubleArrayOf(1.0, 1.0, 1.0),
                    LinearOp.GE, 4.0,
                ),
                Linear.real(
                    intArrayOf(), doubleArrayOf(),
                    intArrayOf(0, 1), doubleArrayOf(2.0, 1.0),
                    LinearOp.LE, 6.0,
                ),
                Linear.real(
                    intArrayOf(), doubleArrayOf(),
                    intArrayOf(1, 2), doubleArrayOf(1.0, 2.0),
                    LinearOp.LE, 5.0,
                ),
            ),
            numRealVars = 3,
            realLower = doubleArrayOf(0.0, 0.0, 0.0),
            realUpper = doubleArrayOf(10.0, 10.0, 10.0),
        ).bake()
        val objective = LinearObjective(realCoefficients = doubleArrayOf(4.0, 2.0, 1.0))
        val check: (Sample) -> Boolean = { s ->
            val y0 = s.reals[0]
            val y1 = s.reals[1]
            val y2 = s.reals[2]
            y0 in -1e-6..10.0 + 1e-6 &&
                y1 in -1e-6..10.0 + 1e-6 &&
                y2 in -1e-6..10.0 + 1e-6 &&
                y0 + y1 + y2 >= 4.0 - 1e-6 &&
                2.0 * y0 + y1 <= 6.0 + 1e-6 &&
                y1 + 2.0 * y2 <= 5.0 + 1e-6
        }
        val lpConfig = LpConfig(LpEmphasis.DEFAULT)

        FiniteBnbSearch(
            problem = problem,
            objective = objective,
            params = BacktrackParams(randomSeed = 0L, lpConfig = lpConfig, toleranceCheck = check),
            lpConfig = lpConfig,
            solveContext = LpSolveContext.finite(true),
            readExternalBound = { Double.POSITIVE_INFINITY },
        ).use { search ->
            val opt = assertIs<MinimizeResult.Optimal>(
                search.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {},
            )
            assertEquals(7.0, opt.objective, 1e-6)
            assertTrue(check(opt.assignment))
        }

        FiniteBnbSearch(
            problem = problem,
            objective = objective,
            params = BacktrackParams(randomSeed = 0L, lpConfig = lpConfig),
            lpConfig = lpConfig,
            solveContext = LpSolveContext.finite(false),
            readExternalBound = { Double.POSITIVE_INFINITY },
        ).use { search ->
            val opt = assertIs<MinimizeResult.Optimal>(
                search.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {},
            )
            assertEquals(7.0, opt.objective, 1e-6)
            assertNotNull(opt.assignment.exactReals)
            assertTrue(check(opt.assignment))
        }
    }

    @Test
    fun `fixed leaf reoptimizes reals when reduced cost fixing changes discrete assignment`() {
        // Root LP sits at x0 = 1/3, x1 = 0, y = 2/3 (objective 4/3). Under external cutoff 5.0,
        // reduced-cost fixing pins x1 = 0 and CP propagates x0 = 1. The stale node LP point y = 2/3
        // remains feasible for y >= 1 - x0 but is suboptimal (2.667 vs true optimum 2.0 at y = 0).
        val problem = Problem.of(
            numBoolVars = 0,
            numIntVars = 2,
            intDomains = arrayOf(IntDomain(0, 1), IntDomain(0, 1)),
            factors = listOf(
                Linear(intArrayOf(3, 3), intArrayOf(0, 1), LinearOp.GE, 1),
                Linear.real(
                    intArrayOf(0), doubleArrayOf(-1.0),
                    intArrayOf(0), doubleArrayOf(-1.0),
                    LinearOp.LE, -1.0,
                ),
            ),
            numRealVars = 1,
            realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(10.0),
        ).bake()
        val objective = LinearObjective(
            intCoefficients = longArrayOf(2L, 100L),
            realCoefficients = doubleArrayOf(1.0),
        )
        val check: (Sample) -> Boolean = { s ->
            val y = s.reals[0]
            y in -1e-6..10.0 + 1e-6 &&
                3L * s.ints[0] + 3L * s.ints[1] >= 1L &&
                s.ints[0] + y >= 1.0 - 1e-6
        }
        val lpConfig = LpConfig(overrides = mapOf(LpTechnique.CUTS to false))

        FiniteBnbSearch(
            problem = problem,
            objective = objective,
            params = BacktrackParams(randomSeed = 0L, lpConfig = lpConfig, toleranceCheck = check),
            lpConfig = lpConfig,
            solveContext = LpSolveContext.finite(true),
            readExternalBound = { 5.0 },
            bnbConfig = BnbConfig(rootCutRounds = false),
        ).use { search ->
            val opt = assertIs<MinimizeResult.Optimal>(
                search.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {},
            )
            assertEquals(2.0, opt.objective, 1e-6)
            assertEquals(listOf(1L, 0L), opt.assignment.ints.toList())
            assertEquals(0.0, opt.assignment.reals[0], 1e-6)
        }
    }

    @Test
    fun `fallback branching splits wide sparse integer domain without midpoint overflow`() {
        val wide = 6_000_000_000_000_000_000L
        val problem = intProblem(
            arrayOf(intDomainFromSurvivors(longArrayOf(-wide, wide)), IntDomain(0L, wide)),
            Linear(intArrayOf(1, -1), intArrayOf(0, 1), LinearOp.LE, 0),
            Linear(intArrayOf(-1, -1), intArrayOf(0, 1), LinearOp.LE, 0),
        ).bake()
        val objective = LinearObjective(intCoefficients = longArrayOf(0L, 1L))
        val lpConfig = LpConfig(overrides = mapOf(LpTechnique.CUTS to false))

        FiniteBnbSearch(
            problem = problem,
            objective = objective,
            params = BacktrackParams(randomSeed = 0L, lpConfig = lpConfig, nodeBudget = NodeBudget(20L)),
            lpConfig = lpConfig,
            solveContext = LpSolveContext.finite(true),
            readExternalBound = { Double.POSITIVE_INFINITY },
            bnbConfig = BnbConfig(rootCutRounds = false),
        ).use { search ->
            val opt = assertIs<MinimizeResult.Optimal>(
                search.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {},
            )
            assertEquals(wide.toDouble(), opt.objective, 1e6)
            assertTrue(opt.assignment.ints[0] == -wide || opt.assignment.ints[0] == wide)
            assertEquals(wide, opt.assignment.ints[1])
        }
    }

    @Test
    fun `integral milp node lp finds optimal witness in numerical mode`() {
        val problem = Problem.of(
            numBoolVars = 0,
            numIntVars = 1,
            intDomains = arrayOf(IntDomain(0, 3)),
            factors = listOf(
                Linear.real(
                    intArrayOf(0), doubleArrayOf(1.0),
                    intArrayOf(0), doubleArrayOf(1.0),
                    LinearOp.GE, 2.5,
                ),
            ),
            numRealVars = 1,
            realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(5.0),
        ).bake()
        val objective = LinearObjective(
            intCoefficients = longArrayOf(3L),
            realCoefficients = doubleArrayOf(1.0),
        )
        val check: (Sample) -> Boolean = { s ->
            val y = s.reals[0]
            y in -1e-6..5.0 + 1e-6 && s.ints[0] + y >= 2.5 - 1e-6
        }
        val lpConfig = LpConfig(overrides = mapOf(LpTechnique.CUTS to false))

        FiniteBnbSearch(
            problem = problem,
            objective = objective,
            params = BacktrackParams(randomSeed = 0L, lpConfig = lpConfig, toleranceCheck = check),
            lpConfig = lpConfig,
            solveContext = LpSolveContext.finite(true),
            readExternalBound = { Double.POSITIVE_INFINITY },
            bnbConfig = BnbConfig(rootCutRounds = false),
        ).use { search ->
            val opt = assertIs<MinimizeResult.Optimal>(
                search.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {},
            )
            assertEquals(2.5, opt.objective, 1e-6)
            assertEquals(0L, opt.assignment.ints[0])
            assertEquals(2.5, opt.assignment.reals[0], 1e-6)
        }
    }

    @Test
    fun `infeasible node and root cut separation survive lp row compaction`() {
        // Bounds-consistent in CP at x3 = 1, yet LP-infeasible since 2*(x0 + x1 + x2) >= 3 > 2.
        val problem = intProblem(
            Array(4) { IntDomain(0, 1) },
            Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.GE, 1),
            Linear(intArrayOf(1, 1), intArrayOf(1, 2), LinearOp.GE, 1),
            Linear(intArrayOf(1, 1), intArrayOf(0, 2), LinearOp.GE, 1),
            Linear(intArrayOf(1, 1, 1, 1), intArrayOf(0, 1, 2, 3), LinearOp.LE, 2),
        ).bake()
        val objective = LinearObjective(intCoefficients = longArrayOf(-1, -1, -1, -1))
        val lpConfig = LpConfig(LpEmphasis.AGGRESSIVE)
        val open = FiniteBnbAdapter.open(
            problem = problem,
            objective = objective,
            params = BacktrackParams(randomSeed = 0L, lpConfig = lpConfig),
            lpConfig = lpConfig,
            solveContext = LpSolveContext.finite(true),
            sink = SolveStatsSink(backend = "bnb"),
            boundSupplier = { Double.POSITIVE_INFINITY },
            onLocalIncumbent = { _, _ -> },
            onDualBound = {},
            stop = ExecutionControl.Never,
            tuning = BnbTuning(
                nodeLpCompactRetiredRows = 1,
                inRootProbeCandidates = 0,
                inRootCutRoundsPerRestart = 1,
            ),
            lpTuning = LpTuning(cut = CutTuning(maxRootCutsPerRound = 1)),
        )
        val adapter = assertIs<FiniteBnbAdapter.OpenOutcome.Ready>(open).adapter
        adapter.use {
            val root = rootNode(id = 0L)
            assertIs<BnbPropagationOutcome.Consistent>(it.syncToNode(root, ExecutionControl.Never))
            val rootLp = assertIs<BnbNodeLpResult.Optimal>(it.solveNodeLp(root, null, ExecutionControl.Never))
            assertIs<BnbNodeLpResult.Optimal>(it.separateRootCuts(root, rootLp, ExecutionControl.Never))

            // Append scoped rows at depth 1, then run an in-root restart while they sit retired so
            // `separateStructuralCuts` binds `relaxation` above the post-compaction row count.
            val zero = ExactLpSide(ExactLpNumber.of(0L))
            val localRows = List(3) { col ->
                BnbLocalRow(
                    LpScopedRow(
                        id = 0L,
                        terms = ExactLpRowTerms.fromColumns(intArrayOf(col, 3)) { ExactLpNumber.of(1L) },
                        rhs = ExactLpNumber.of(2L),
                        logical = ExactLpColumn(ExactLpBounds(lower = zero), integral = false),
                        metadata = ExactLpRow(global = false),
                    ),
                )
            }
            val depthOne = BnbNode(
                id = 1L,
                parent = root,
                depth = 1,
                boundChanges = listOf(BnbBoundChange(0, upper = false, ExactLpNumber.of(1L))),
                localRows = localRows,
                dualBound = rootLp.certifiedBound,
                exactDualBound = rootLp.exactBound,
                warmBasis = rootLp.basis,
                branchColumn = 0,
                branchUpper = false,
                branchFraction = 0.5,
                parentLpObjective = rootLp.objective,
                estimate = rootLp.certifiedBound,
            )
            assertIs<BnbPropagationOutcome.Consistent>(it.syncToNode(depthOne, ExecutionControl.Never))
            val rowsBeforeCompact = it.driver.solver.state.model.m

            it.onInRootRestart(ExecutionControl.Never)

            val sibling = BnbNode(
                id = 2L,
                parent = root,
                depth = 1,
                boundChanges = listOf(BnbBoundChange(1, upper = false, ExactLpNumber.of(1L))),
                localRows = emptyList(),
                dualBound = rootLp.certifiedBound,
                exactDualBound = rootLp.exactBound,
                warmBasis = null,
                branchColumn = 1,
                branchUpper = false,
                branchFraction = 0.5,
                parentLpObjective = rootLp.objective,
                estimate = rootLp.certifiedBound,
            )
            assertIs<BnbPropagationOutcome.Consistent>(it.syncToNode(sibling, ExecutionControl.Never))

            val infeasibleNode = BnbNode(
                id = 3L,
                parent = root,
                depth = 1,
                boundChanges = listOf(BnbBoundChange(3, upper = false, ExactLpNumber.of(1L))),
                localRows = emptyList(),
                dualBound = rootLp.certifiedBound,
                exactDualBound = rootLp.exactBound,
                warmBasis = null,
                branchColumn = 3,
                branchUpper = false,
                branchFraction = 0.5,
                parentLpObjective = rootLp.objective,
                estimate = rootLp.certifiedBound,
            )
            assertIs<BnbPropagationOutcome.Consistent>(it.syncToNode(infeasibleNode, ExecutionControl.Never))
            assertTrue(it.driver.solver.state.model.m < rowsBeforeCompact)

            assertIs<BnbNodeLpResult.Infeasible>(it.solveNodeLp(infeasibleNode, null, ExecutionControl.Never))
            it.onInRootRestart(ExecutionControl.Never)
        }
    }
}
