package com.eignex.klause.solver.pipeline.integer

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.backtrack.NodeBudget
import com.eignex.klause.formats.smtlib.SmtLibPolynomial
import com.eignex.klause.formats.smtlib.admitSmt
import com.eignex.klause.formats.smtlib.integerSource
import com.eignex.klause.ir.NonlinearIntegerProblem
import com.eignex.klause.result.SolveResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.incumbent.Candidate
import com.eignex.klause.solver.incumbent.CompletedEnginePublication
import com.eignex.klause.solver.incumbent.EngineInvocation
import com.eignex.klause.solver.incumbent.ModelIdentity
import com.eignex.klause.solver.incumbent.Verification
import com.eignex.klause.solver.incumbent.witnessCertificate
import com.eignex.klause.solver.neighborhood.ExactNeighborhoodCondition
import com.eignex.klause.solver.neighborhood.ExactNeighborhoodResult
import com.eignex.klause.solver.open.NonlinearIntegerTheoryParams
import com.eignex.klause.solver.open.OpenTheoryResult
import com.eignex.klause.solver.open.PolynomialStrategyParams
import com.eignex.klause.solver.open.PolynomialTheoryParams
import com.eignex.klause.solver.open.algebraicRealValue
import com.eignex.klause.solver.open.pipelineRequest
import com.eignex.klause.solver.pipeline.linear.OpenTheoryPipeline
import com.eignex.klause.solver.pipeline.polynomial.polynomialWitnessVerifier
import com.eignex.klause.solver.pipeline.source
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.source.SourceProblemRoute
import com.eignex.klause.solver.source.pipelineRoute
import com.eignex.klause.theory.qfnra.PolynomialCondition
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import com.eignex.util.concurrent.AtomicCells
import com.eignex.util.concurrent.ExecutionScope
import com.eignex.util.concurrent.executionScope
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.parseBigInt
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.times
import com.eignex.util.numbers.toLongExact
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertSame
import kotlin.test.assertTrue

class NonlinearIntegerTheoryRequestTest {
    @Test
    fun `parallel neighborhoods leave exact decisions funded and charge their parent once`() {
        val budget = NodeBudget(132L)
        repeat(4) { budget.spend() }
        val neighborhoods = budget.neighborhoodShare()
        assertEquals(32L, neighborhoods.limit)
        neighborhoods.spendMoves(24)
        repeat(2) { neighborhoods.spend() }
        assertTrue(neighborhoods.exhausted())
        assertEquals(96L, budget.decisionsLeft())
        repeat(96) { budget.spend() }
        assertEquals(132L, budget.spent)
    }

    @Test
    fun `a nonlinear request should keep the prepared source declaration mapping`() {
        val source = integerModel(
            "(declare-const x Real) (declare-const n Int) " +
                "(assert (= (* n n) 4)) (assert (= (* x x) (to_real n)))",
        )

        val request = source.pipelineRequest()

        assertTrue(request.preparedPlan.belongsTo(source))
        assertEquals(1, request.preparedPlan.integerCoordinate(0))
        assertEquals(0, request.preparedPlan.realCoordinate(0))
    }

    @Test
    fun `every engine should find a checked open integer square witness`() {
        val source = integerModel("(declare-const n Int) (assert (= (* n n) 4))")

        val engines = listOf(FiniteEngine.BACKTRACK, FiniteEngine.LOCAL_SEARCH, FiniteEngine.ALNS, FiniteEngine.MIXED)
        for (engine in engines) {
            val execution = OpenTheoryPipeline.execute(source.pipelineRequest(), engine = engine)

            val witness = assertIs<OpenTheoryResult.Sat>(execution.result).assignment
            val value = parseBigInt(witness.intValue(0))
            assertEquals(parseBigInt("4"), value * value)
            assertTrue(execution.stats.workSpent > 0)
        }
    }

    @Test
    fun `heuristic neighborhoods should preserve arbitrary width integer output`() {
        val source = integerModel(
            "(declare-const n Int) (assert (= n 100000000000000000000)) " +
                "(assert (= (* n n) 10000000000000000000000000000000000000000))",
        )

        for (engine in listOf(FiniteEngine.LOCAL_SEARCH, FiniteEngine.ALNS)) {
            val execution = OpenTheoryPipeline.execute(source.pipelineRequest(), engine = engine)

            val witness = assertIs<OpenTheoryResult.Sat>(execution.result).assignment
            assertEquals("100000000000000000000", witness.intValue(0))
            assertTrue(execution.result.stats.ls.moves.sum > 0)
        }
    }

    @Test
    fun `mixed output mapping should separate interleaved real and integer declarations`() {
        val source = integerModel(
            "(declare-const x Real) (declare-const n Int) " +
                "(assert (= (* n n) 4)) (assert (> n 0)) (assert (= (* x x) (to_real n)))",
        )

        val execution = OpenTheoryPipeline.execute(source.pipelineRequest(), engine = FiniteEngine.BACKTRACK)

        val witness = assertIs<OpenTheoryResult.Sat>(execution.result).assignment
        assertEquals("2", witness.intValue(0))
        assertNotNull(witness.algebraicRealValue(0))
    }

    @Test
    fun `nonlinear neighborhoods should publish their source binding and coordinate mapping`() {
        val source = integerModel(
            "(declare-const x Real) (declare-const n Int) " +
                "(assert (= (* n n) 4)) (assert (= (* x x) (to_real n)))",
        )
        val request = source.pipelineRequest()
        val params = assuming(Assumptions(ints = mapOf(0 to 2L)))
        val binding = EngineInvocation(
            request.preparedPlan,
            ModelIdentity.of(source),
            sourceAssumptions = params.polynomial.strategy.assumptions,
        )
        val invocation = NonlinearIntegerInvocation(request, params, FiniteEngine.LOCAL_SEARCH, binding)
        val condition = ExactNeighborhoodCondition(emptyMap(), emptyMap(), emptyMap())

        val result = invocation.check(condition, ExecutionControl.Never)

        val sample = assertIs<ExactNeighborhoodResult.Witness>(result).sample
        val publication = assertIs<CompletedEnginePublication.Witness>(sample.witnessCertificate?.publication)
        assertSame(binding, publication.invocation)
        assertEquals("2", publication.sample.exactIntValue(0).toString())
        assertNotNull(publication.sample.algebraicReals?.get(0))
        assertIs<Verification.Accepted<*, *>>(
            polynomialWitnessVerifier(binding, ExecutionControl.Never)
                .verify(Candidate(sample, null)),
        )
    }

    @Test
    fun `finite mixed products should complete through finite source ownership`() {
        val source = (
            admitSmt(
                "(declare-const n Int) (declare-const x Real) " +
                    "(assert (and (<= 1 n 3) (<= 1.0 x 2.0) (= (* (to_real n) x) 6.0)))",
            ))
        val route = assertIs<SourceProblemRoute.Finite>(source.model.pipelineRoute())

        val result = BacktrackSolver.source(route.problem).solve(BacktrackParams(randomSeed = 0L))

        val witness = assertIs<OpenTheoryResult.Sat>(result).assignment
        assertEquals("3", witness.intValue(source.intVarNames.getValue("n")))
        assertEquals("2", witness.realValue(source.realVarNames.getValue("x")))
    }

    @Test
    fun `failed exact integer neighborhoods should keep unknown proof status`() {
        val source = integerModel("(declare-const n Int) (assert (= (* n n) 2))")

        val execution = OpenTheoryPipeline.execute(
            source.pipelineRequest(),
            NonlinearIntegerTheoryParams(
                maximumCandidates = 2,
                maximumMoves = 2,
            ),
            FiniteEngine.LOCAL_SEARCH,
        )

        assertIs<OpenTheoryResult.Unknown>(execution.result)
        assertTrue(execution.result.stats.ls.moves.sum > 0)
    }

    @Test
    fun `adaptive neighborhoods should reach a witness beyond fifty doublings of their window`() {
        val source = integerModel(
            "(declare-const n Int) (assert (> n 0)) " +
                "(assert (= (* n n) 1461501637330902918203684832716283019655932542976))",
        )

        val execution = OpenTheoryPipeline.execute(
            source.pipelineRequest(),
            NonlinearIntegerTheoryParams(maximumMoves = 5_000),
            FiniteEngine.ALNS,
        )

        val witness = assertIs<OpenTheoryResult.Sat>(execution.result).assignment
        assertEquals("1208925819614629174706176", witness.intValue(0))
    }

    @Test
    fun `adaptive neighborhoods should reach a distant witness within a node budget`() {
        val source = integerModel("(declare-const n Int) (assert (> n 0)) (assert (= (* n n) 1099511627776))")

        val execution = OpenTheoryPipeline.execute(
            source.pipelineRequest(),
            NonlinearIntegerTheoryParams(nodeBudget = NodeBudget(2_000L)),
            FiniteEngine.ALNS,
        )

        val witness = assertIs<OpenTheoryResult.Sat>(execution.result).assignment
        assertEquals("1048576", witness.intValue(0))
    }

    @Test
    fun `Boolean invocation assumptions should stay local to the source call`() {
        val source = integerModel("(declare-const n Int) (declare-const p Bool) (assert (= (* n n) 4)) (assert p)")
        val rejected = assuming(Assumptions.None.withBool(0, false))

        val conditioned = OpenTheoryPipeline.execute(source.pipelineRequest(), rejected, FiniteEngine.BACKTRACK)
        val fresh = OpenTheoryPipeline.execute(source.pipelineRequest(), engine = FiniteEngine.BACKTRACK)

        assertIs<OpenTheoryResult.Unsat>(conditioned.result)
        assertTrue(assertIs<OpenTheoryResult.Sat>(fresh.result).assignment.boolValue(0))
    }

    @Test
    fun `native work charges should stay cumulative across heuristic callbacks`() {
        val source = integerModel("(declare-const n Int) (assert (= (* n n) 2))")
        var charged = 0L
        val cancellation = ExecutionControl(accounting = WorkMeter { charged += it })

        val execution = OpenTheoryPipeline.execute(
            source.pipelineRequest(),
            NonlinearIntegerTheoryParams(
                polynomial = PolynomialTheoryParams(maximumWork = 128, cancellation = cancellation),
                maximumMoves = 8,
            ),
            FiniteEngine.LOCAL_SEARCH,
        )

        assertEquals(TerminationReason.BudgetExhausted, assertIs<OpenTheoryResult.Unknown>(execution.result).reason)
        assertEquals(charged, execution.stats.workSpent)
        assertTrue(charged >= 128)
    }

    @Test
    fun `parallel nonlinear integer workers should preserve the source coordinates`() {
        val input = integerModel("(declare-const x Int) (declare-const y Int) (assert (= x 3)) (assert (= (* x y) 21))")
        val request = input.pipelineRequest()
        val params = assuming(Assumptions(ints = mapOf(0 to 3L, 1 to 7L)))

        for (engine in listOf(FiniteEngine.MIXED, FiniteEngine.LOCAL_SEARCH)) {
            val execution = OpenTheoryPipeline.execute(request, params, engine, 4)

            val sat = assertIs<OpenTheoryResult.Sat>(execution.result)
            assertEquals("3", sat.assignment.intValue(0))
            assertEquals("7", sat.assignment.intValue(1))
            assertEquals(if (engine == FiniteEngine.MIXED) 3 else 4, sat.stats.portfolio.arms.size)
        }
    }

    @Test
    fun `parallel complete search runs without portfolio arms and respects pins`() {
        val request = integerModel(
            "(declare-const x Int) (declare-const y Int) (assert (= (* x y) 21))",
        ).pipelineRequest()
        val params = assuming(Assumptions(ints = mapOf(0 to 3L)))
        for (engine in listOf(FiniteEngine.FIXED, FiniteEngine.BACKTRACK)) {
            val sat = assertIs<OpenTheoryResult.Sat>(OpenTheoryPipeline.execute(request, params, engine, 3).result)
            assertEquals("7", sat.assignment.intValue(1))
            assertTrue(sat.stats.portfolio.arms.isEmpty())
            assertEquals(0.0, sat.stats.ls.moves.sum)
        }
    }

    @Test
    fun `paused parallel integer branches must all resume before a refutation`() {
        val source = integerModel(
            "(declare-const x Int) (declare-const y Int) " +
                "(assert (and (>= x 1) (<= x 8) (>= y 1) (<= y 8) (= (* x x) (* 2 (* y y)))))",
        )
        executionScope(3) { scope ->
            branchAndBound(source, maxNodes = 64L, scope = scope).use { search ->
                assertNull(search.runSlice(ExecutionControl.Never, Long.MAX_VALUE, 1))
                assertIs<SolveResult.Unsat>(search.finishWithin(1_000))
            }
        }
    }

    @Test
    fun `parallel integer search leaves unfunded branches unresolved`() {
        val source = integerModel(
            "(declare-const x Int) (declare-const y Int) " +
                "(assert (and (>= x 1) (>= y 1) (= (* x x) (* 2 (* y y)))))",
        )
        val budget = NodeBudget(1)
        val result = OpenTheoryPipeline.execute(
            source.pipelineRequest(), NonlinearIntegerTheoryParams(nodeBudget = budget), FiniteEngine.FIXED, 3,
        ).result
        assertEquals(TerminationReason.BudgetExhausted, assertIs<OpenTheoryResult.Unknown>(result).reason)
        assertTrue(budget.exhausted() && budget.spent <= budget.limit)
    }

    @Test
    fun `parallel complete search has one arithmetic allowance across branches`() {
        val source = integerModel(
            "(declare-const x Int) (declare-const y Int) " +
                "(assert (and (>= x 1) (>= y 1) (= (* x x) (* 2 (* y y)))))",
        )
        val charged = AtomicCells.newLong()
        val limit = 50_000L
        val params = NonlinearIntegerTheoryParams(
            polynomial = PolynomialTheoryParams(
                maximumWork = limit,
                cancellation = ExecutionControl(accounting = WorkMeter { charged.add(it) }),
            ),
        )
        val execution = OpenTheoryPipeline.execute(source.pipelineRequest(), params, FiniteEngine.BACKTRACK, 3)
        assertEquals(TerminationReason.BudgetExhausted, assertIs<OpenTheoryResult.Unknown>(execution.result).reason)
        assertTrue(charged.load() in 1..limit)
        assertEquals(charged.load(), execution.stats.workSpent)
    }

    @Test
    fun `mixed integer arms and branches charge the same containing work meter`() {
        val source = integerModel(
            "(declare-const x Int) (declare-const y Int) " +
                "(assert (and (>= x 1) (>= y 1) (= (* x x) (* 2 (* y y)))))",
        )
        val charged = AtomicCells.newLong()
        val params = NonlinearIntegerTheoryParams(
            polynomial = PolynomialTheoryParams(
                maximumWork = 10_000,
                cancellation = ExecutionControl(accounting = WorkMeter { charged.add(it) }),
            ),
        )
        val execution = OpenTheoryPipeline.execute(source.pipelineRequest(), params, FiniteEngine.MIXED, 4)
        assertIs<OpenTheoryResult.Unknown>(execution.result)
        assertTrue(charged.load() in 1..10_000L)
        assertEquals(charged.load(), execution.stats.workSpent)
        assertTrue(execution.result.stats.portfolio.arms.all { it.failures == 0L })
    }

    @Test
    fun `a mixed nonlinear integer portfolio should find a witness when branching has no decisions`() {
        val source = integerModel("(declare-const n Int) (assert (= (* n n) 4))")
        val params = NonlinearIntegerTheoryParams(
            polynomial = PolynomialTheoryParams(
                strategy = PolynomialStrategyParams(backtrack = BacktrackParams(maxDecisions = 0L)),
            ),
        )

        val execution = OpenTheoryPipeline.execute(source.pipelineRequest(), params, FiniteEngine.MIXED)

        val witness = assertIs<OpenTheoryResult.Sat>(execution.result).assignment
        val value = parseBigInt(witness.intValue(0))
        assertEquals(parseBigInt("4"), value * value)
    }

    @Test
    fun `parallel neighborhoods should report an exhausted node budget`() {
        val source = integerModel(
            "(declare-const x Int) (declare-const y Int) (assert (= (- (* x x) (* 61 (* y y))) 1)) (assert (> y 0))",
        )

        val execution = OpenTheoryPipeline.execute(
            source.pipelineRequest(),
            NonlinearIntegerTheoryParams(nodeBudget = NodeBudget(64L)),
            FiniteEngine.LOCAL_SEARCH,
            2,
        )

        assertEquals(TerminationReason.BudgetExhausted, assertIs<OpenTheoryResult.Unknown>(execution.result).reason)
    }

    @Test
    fun `shared integer branching should refute fractional nonlinear real relaxations`() {
        val sources = listOf(
            "(declare-const n Int) (assert (= (* n n n) 2))",
            "(declare-const x Int) (declare-const y Int) " +
                "(assert (and (>= x 0) (>= y 0) (= (+ (* x x) (* y y)) 6)))",
            "(declare-const n Int) (declare-const p Bool) " +
                "(assert (or (and p (= (* n n) 5)) (and (not p) (= (* n n n) 2))))",
        ).map(::integerModel)

        for (source in sources) {
            for (engine in listOf(FiniteEngine.BACKTRACK, FiniteEngine.FIXED, FiniteEngine.MIXED)) {
                val execution = OpenTheoryPipeline.execute(source.pipelineRequest(), engine = engine)

                assertIs<OpenTheoryResult.Unsat>(execution.result)
            }
        }
    }

    @Test
    fun `shared integer branching should refute wide arbitrary precision fractional relaxations`() {
        val source = integerModel(
            "(declare-const n Int) (assert (= (* n n) 10000000000000000000000000000000000000001))",
        )

        val execution = OpenTheoryPipeline.execute(source.pipelineRequest(), engine = FiniteEngine.MIXED)

        assertIs<OpenTheoryResult.Unsat>(execution.result)
    }

    @Test
    fun `unresolved branches after node budget exhaustion should remain unknown`() {
        val sources = listOf(
            "(declare-const x Int) (declare-const y Int) " +
                "(assert (and (>= x (- 9)) (<= x 9) (>= y (- 9)) (<= y 9) (= (+ (* x x) (* y y)) 149)))" to 1L,
            "(declare-const x Int) (declare-const y Int) " +
                "(assert (and (>= x 1) (>= y 1) (= (* x x) (* 2 (* y y)))))" to 6L,
        )

        for ((smt, limit) in sources) {
            val source = integerModel(smt)
            for (engine in listOf(FiniteEngine.BACKTRACK, FiniteEngine.MIXED)) {
                val execution = OpenTheoryPipeline.execute(
                    source.pipelineRequest(),
                    NonlinearIntegerTheoryParams(maximumCandidates = limit, nodeBudget = NodeBudget(limit)),
                    engine = engine,
                )

                val unknown = assertIs<OpenTheoryResult.Unknown>(execution.result)
                assertEquals(TerminationReason.BudgetExhausted, unknown.reason)
            }
        }
    }

    @Test
    fun `modular refutation should close congruence contradictions at the root node`() {
        val sources = listOf(
            "(declare-const x Int) (declare-const y Int) (assert (= (- (* x x) (* 4 y)) 2))",
            "(declare-const x Int) (declare-const y Int) (assert (= (* 2 (* x x)) (+ (* 2 (* y y)) 1)))",
            "(declare-const k Int) (declare-const q Int) " +
                "(assert (= (* (+ (* 2 k) 1) (+ (* 2 k) 1)) (+ (* 8 q) 5)))",
            "(declare-const x Int) (declare-const y Int) " +
                "(assert (or (= (+ (* x x) (* y y)) 3) (= (- (* x x) (* 4 y)) 2)))",
        ).map(::integerModel)

        for (source in sources) {
            val execution = OpenTheoryPipeline.execute(
                source.pipelineRequest(),
                NonlinearIntegerTheoryParams(maximumCandidates = 1L, nodeBudget = NodeBudget(1L)),
                engine = FiniteEngine.BACKTRACK,
            )

            assertIs<OpenTheoryResult.Unsat>(execution.result)
        }
    }

    @Test
    fun `child node tightening and shared root preparation should prune infeasible subtrees and keep witnesses`() {
        val unsat = integerModel(
            "(declare-const x Int) (declare-const y Int) (declare-const z Int) " +
                "(assert (and (>= x 1) (<= x 2) (= (- (* x y y) (* 4 z)) 2) (= x 1)))",
        )
        assertIs<OpenTheoryResult.Unsat>(
            OpenTheoryPipeline.execute(unsat.pipelineRequest(), engine = FiniteEngine.BACKTRACK).result,
        )

        val eliminatedSat = integerModel(
            "(declare-const x Int) (declare-const y Int) (declare-const t Int) " +
                "(assert (and (= t (+ (* x x) 1)) (>= x 1) (>= (* x x) 2) (= y (+ t 2))))",
        )
        val sat = assertIs<OpenTheoryResult.Sat>(
            OpenTheoryPipeline.execute(eliminatedSat.pipelineRequest(), engine = FiniteEngine.BACKTRACK).result,
        ).assignment
        val x = parseBigInt(sat.intValue(0))
        val y = parseBigInt(sat.intValue(1))
        val t = parseBigInt(sat.intValue(2))
        assertTrue(x >= parseBigInt("2"))
        assertEquals(x * x + parseBigInt("1"), t)
        assertEquals(t + parseBigInt("2"), y)
    }

    @Test
    fun `work exhaustion during node envelope tightening should return unknown cleanly`() {
        val source = integerModel(
            "(declare-const x Int) (declare-const y Int) " +
                "(assert (and (>= x 1) (<= x 5) (>= y 1) (<= y 5) (= (* x y) (+ (* 2 x) (* 2 y) 3))))",
        )
        for (limit in listOf(10L, 40L, 120L, 400L)) {
            val execution = OpenTheoryPipeline.execute(
                source.pipelineRequest(),
                NonlinearIntegerTheoryParams(polynomial = PolynomialTheoryParams(maximumWork = limit)),
                engine = FiniteEngine.BACKTRACK,
            )

            val unknown = assertIs<OpenTheoryResult.Unknown>(execution.result)
            assertEquals(TerminationReason.BudgetExhausted, unknown.reason)
        }
    }

    @Test
    fun `shared integer branching should find checked witnesses across fractional relaxations`() {
        val mixed = integerModel(
            "(declare-const n Int) (declare-const r Real) " +
                "(assert (and (>= n 1) (>= (* n n) 2) (= (* r r) (+ (to_real n) 0.5))))",
        )

        for (engine in listOf(FiniteEngine.BACKTRACK, FiniteEngine.MIXED)) {
            val execution = OpenTheoryPipeline.execute(mixed.pipelineRequest(), engine = engine)

            val witness = assertIs<OpenTheoryResult.Sat>(execution.result).assignment
            val n = parseBigInt(witness.intValue(0))
            assertTrue(n >= parseBigInt("2"))
            assertNotNull(witness.algebraicRealValue(0))
        }
    }

    @Test
    fun `resumable branch and bound slices should pause and resume to refutation`() {
        val source = integerModel(
            "(declare-const x Int) (declare-const y Int) " +
                "(assert (and (>= x 1) (<= x 5) (>= y 1) (<= y 5) (= (* x y) (+ (* 2 x) (* 2 y) 3))))",
        )
        val search = branchAndBound(source, maxNodes = 64L)

        search.use { bnb ->
            assertNull(bnb.runSlice(ExecutionControl.Never, Long.MAX_VALUE, 1L))
            val workAfterFirst = bnb.work
            assertTrue(workAfterFirst > 0L)

            assertIs<SolveResult.Unsat>(bnb.finishWithin(slices = 1_000))
            assertTrue(bnb.work >= workAfterFirst)
        }
    }

    @Test
    fun `already funded node should resume after slice pause when node allowance is exhausted`() {
        val source = integerModel("(declare-const n Int) (assert (= (* n n) 4))")
        val budget = NodeBudget(1L)
        val search = branchAndBound(source, maxNodes = 1L, budget)

        search.use { bnb ->
            val sat = assertIs<SolveResult.Sat>(bnb.finishWithin(slices = 100))
            val value = sat.assignment.exactIntValue(0)
            assertEquals(parseBigInt("4"), value * value)
            assertEquals(1L, budget.spent)
        }
    }

    @Test
    fun `region congruence refutation should prune modularly infeasible disjunct and find witness`() {
        val source = integerModel(
            "(declare-const x Int) (declare-const y Int) " +
                "(assert (or (= (* 2 (- x y)) 1) (and (= x 3) (= (* y y) 4))))",
        )

        val execution = OpenTheoryPipeline.execute(source.pipelineRequest(), engine = FiniteEngine.BACKTRACK)

        val witness = assertIs<OpenTheoryResult.Sat>(execution.result).assignment
        assertEquals(parseBigInt("3"), parseBigInt(witness.intValue(0)))
        val y = parseBigInt(witness.intValue(1))
        assertEquals(parseBigInt("4"), y * y)
    }

    @Test
    fun `cheap nonlinear integer refutation should close node one without branching`() {
        val cases = listOf(
            "(declare-const x Int) (declare-const y Int) (declare-const z Int) (declare-const w Int) " +
                "(assert (and (> x y) (> y z) (>= z (- x 1)) (= w (* x y))))",
            "(declare-const x Int) (declare-const y Int) " +
                "(assert (and (>= x 1) (<= x 8) (>= y 1) (<= y 8) (= (* x x) (* 2 (* y y)))))",
            "(declare-const x Int) (declare-const y Int) " +
                "(assert (and (>= x 2) (<= x 6) (= (* x y) 7)))",
        )
        for (smt in cases) {
            val source = integerModel(smt)
            val execution = OpenTheoryPipeline.execute(
                source.pipelineRequest(),
                NonlinearIntegerTheoryParams(maximumCandidates = 1L, nodeBudget = NodeBudget(1L)),
                engine = FiniteEngine.BACKTRACK,
            )

            assertIs<OpenTheoryResult.Unsat>(execution.result, smt)
        }
    }

    @Test
    fun `cad work cutoff should refute unsat models through exact boolean and integer partition splits`() {
        val unsatWithBool = integerModel(
            "(declare-const b Bool) (declare-const x Int) (declare-const y Int) " +
                "(assert (and (>= x 1) (<= x 5) (>= y 1) (<= y 5) " +
                "(or (and b (= (* x y) (+ (* 2 x) (* 2 y) 3))) " +
                "(and (not b) (= (* x y) (+ (* 2 x) (* 2 y) 3))))))",
        )
        branchAndBound(unsatWithBool, maxNodes = 64L, initialCadWorkBudget = 16L).use { bnb ->
            assertIs<SolveResult.Unsat>(bnb.finishWithin(slices = 1_000))
        }
    }

    @Test
    fun `cad work cutoff should preserve sat witnesses across fallback partition splits`() {
        val satUnbounded = integerModel(
            "(declare-const x Int) (declare-const y Int) " +
                "(assert (and (= (* x y) 6) (= (+ x y) 5)))",
        )
        branchAndBound(satUnbounded, maxNodes = 64L, initialCadWorkBudget = 16L).use { bnb ->
            val sat = assertIs<SolveResult.Sat>(bnb.finishWithin(slices = 1_000))
            val x = sat.assignment.exactIntValue(0)
            val y = sat.assignment.exactIntValue(1)
            assertEquals(parseBigInt("6"), x * y)
            assertEquals(parseBigInt("5"), x + y)
        }
    }

    @Test
    fun `remainder disequality should refute parity contradictions at the root node`() {
        val parityMod = integerModel(
            "(declare-const b Int) (declare-const p Int) (declare-const d Int) " +
                "(declare-const qp Int) (declare-const qd Int) (declare-const rd Int) " +
                "(assert (and (= p (* 2 qp)) (= d (+ (* 2 qd) rd)) (>= rd 0) (<= rd 1) " +
                "(not (= rd 0)) (= (* b p) d)))",
        )

        val execution = OpenTheoryPipeline.execute(
            parityMod.pipelineRequest(),
            NonlinearIntegerTheoryParams(maximumCandidates = 1L, nodeBudget = NodeBudget(1L)),
            engine = FiniteEngine.BACKTRACK,
        )

        assertIs<OpenTheoryResult.Unsat>(execution.result)
    }

    @Test
    fun `half bounded bilinear envelopes should refute infeasible systems at the root node`() {
        val halfBoundedBilinear = integerModel(
            "(declare-const c Int) (declare-const y Int) (declare-const l0 Int) (declare-const l3 Int) " +
                "(declare-const l4 Int) " +
                "(assert (and (>= y 1) (<= (+ c y) 0) (>= l0 0) (>= l3 0) (>= l4 0) " +
                "(= (+ (- l0) (- l3) l4) 0) (> (+ l3 (* c l4) (- 1)) 0)))",
        )

        val execution = OpenTheoryPipeline.execute(
            halfBoundedBilinear.pipelineRequest(),
            NonlinearIntegerTheoryParams(maximumCandidates = 1L, nodeBudget = NodeBudget(1L)),
            engine = FiniteEngine.BACKTRACK,
        )

        assertIs<OpenTheoryResult.Unsat>(execution.result)
    }

    @Test
    fun `cad work and projection cutoffs should enumerate small span ternary nonlinear integers cleanly`() {
        val ternaryUnsat = integerModel(
            "(declare-const w Int) (declare-const c Int) (declare-const y Int) " +
                "(declare-const l0 Int) (declare-const l3 Int) (declare-const l4 Int) " +
                "(assert (and (>= w (- 1)) (<= w 1) (>= y 1) (<= (+ c (* w y)) 0) " +
                "(>= l0 0) (>= l3 0) (>= l4 0) (= (+ (- l0) (- l3) (* w l4)) 0) " +
                "(> (+ l3 (* c l4) (- 1)) 0)))",
        )
        val cutoffs = listOf(
            16L to NONLINEAR_NODE_CAD_INITIAL_PROJECTIONS,
            NONLINEAR_NODE_CAD_INITIAL_WORK to 1L,
        )

        for ((workCutoff, projectionCutoff) in cutoffs) {
            branchAndBound(
                ternaryUnsat,
                maxNodes = 64L,
                initialCadWorkBudget = workCutoff,
                initialCadProjectionBudget = projectionCutoff,
            ).use { bnb ->
                assertIs<SolveResult.Unsat>(bnb.finishWithin(slices = 1_000))
            }
        }
    }

    private fun integerModel(script: String): NonlinearIntegerProblem =
        SmtLibPolynomial.parse(script).integerSource()

    private fun assuming(assumptions: Assumptions) = NonlinearIntegerTheoryParams(
        polynomial = PolynomialTheoryParams(strategy = PolynomialStrategyParams(assumptions = assumptions)),
    )

    private fun branchAndBound(
        source: NonlinearIntegerProblem,
        maxNodes: Long,
        budget: NodeBudget? = null,
        initialCadWorkBudget: Long = NONLINEAR_NODE_CAD_INITIAL_WORK,
        initialCadProjectionBudget: Long = NONLINEAR_NODE_CAD_INITIAL_PROJECTIONS,
        scope: ExecutionScope? = null,
    ) = NonlinearIntegerBnbSearch(
        source = source,
        pins = PolynomialCondition(),
        polynomial = PolynomialTheoryParams(),
        maxNodes = maxNodes,
        external = ExecutionControl.Never,
        nodeAllowance = budget?.allowance,
        scope = scope,
        buildSample = { assignment, ints ->
            Sample(
                assignment.bools,
                LongArray(ints.size) { ints[it].toLongExact() },
                doubleArrayOf(),
                exactInts = ints,
            )
        },
        onProgress = { _, _, _ -> },
        initialCadWorkBudget = initialCadWorkBudget,
        initialCadProjectionBudget = initialCadProjectionBudget,
    )

    // Runs one-node slices until one of them returns a verdict.
    private fun NonlinearIntegerBnbSearch.finishWithin(slices: Int): SolveResult? {
        repeat(slices) { runSlice(ExecutionControl.Never, Long.MAX_VALUE, 1L)?.let { return it } }
        return null
    }
}
