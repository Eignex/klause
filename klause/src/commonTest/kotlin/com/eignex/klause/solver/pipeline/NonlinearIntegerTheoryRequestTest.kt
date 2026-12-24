package com.eignex.klause.solver.pipeline

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.backtrack.NodeBudget
import com.eignex.klause.formats.smtlib.SmtLibPolynomial
import com.eignex.klause.formats.smtlib.admitSmt
import com.eignex.klause.formats.smtlib.integerSource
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
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.source
import com.eignex.klause.theory.qfnra.PolynomialCondition
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.parseBigInt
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
    fun `a nonlinear request should keep the prepared source declaration mapping`() {
        val source = SmtLibPolynomial.parse(
            "(declare-const x Real) (declare-const n Int) " +
                "(assert (= (* n n) 4)) (assert (= (* x x) (to_real n)))",
            allowIntegers = true,
        ).integerSource()

        val request = source.pipelineRequest()

        assertTrue(request.preparedPlan.belongsTo(source))
        assertEquals(1, request.preparedPlan.integerCoordinate(0))
        assertEquals(0, request.preparedPlan.realCoordinate(0))
        assertEquals(null, request.preparedPlan.finiteIntegerCoordinate(0))
    }

    @Test
    fun `every engine should find a checked open integer square witness`() {
        val source = SmtLibPolynomial.parse(
            "(declare-const n Int) (assert (= (* n n) 4))",
            allowIntegers = true,
        ).integerSource()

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
        val source = SmtLibPolynomial.parse(
            "(declare-const n Int) (assert (= n 100000000000000000000)) " +
                "(assert (= (* n n) 10000000000000000000000000000000000000000))",
            allowIntegers = true,
        ).integerSource()

        for (engine in listOf(FiniteEngine.LOCAL_SEARCH, FiniteEngine.ALNS)) {
            val execution = OpenTheoryPipeline.execute(source.pipelineRequest(), engine = engine)

            val witness = assertIs<OpenTheoryResult.Sat>(execution.result).assignment
            assertEquals("100000000000000000000", witness.intValue(0))
            assertTrue(execution.result.stats.ls.moves.sum > 0)
        }
    }

    @Test
    fun `mixed output mapping should separate interleaved real and integer declarations`() {
        val source = SmtLibPolynomial.parse(
            "(declare-const x Real) (declare-const n Int) " +
                "(assert (= (* n n) 4)) (assert (> n 0)) (assert (= (* x x) (to_real n)))",
            allowIntegers = true,
        ).integerSource()

        val execution = OpenTheoryPipeline.execute(source.pipelineRequest(), engine = FiniteEngine.BACKTRACK)

        val witness = assertIs<OpenTheoryResult.Sat>(execution.result).assignment
        assertEquals("2", witness.intValue(0))
        assertNotNull(witness.algebraicRealValue(0))
    }

    @Test
    fun `nonlinear neighborhoods should publish their source binding and coordinate mapping`() {
        val source = SmtLibPolynomial.parse(
            "(declare-const x Real) (declare-const n Int) " +
                "(assert (= (* n n) 4)) (assert (= (* x x) (to_real n)))",
            allowIntegers = true,
        ).integerSource()
        val request = source.pipelineRequest()
        val params = NonlinearIntegerTheoryParams(
            polynomial = PolynomialTheoryParams(
                strategy = PolynomialStrategyParams(assumptions = Assumptions(ints = mapOf(0 to 2L))),
            ),
        )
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
        val source = SmtLibPolynomial.parse(
            "(declare-const n Int) (assert (= (* n n) 2))",
            allowIntegers = true,
        ).integerSource()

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
        val source = SmtLibPolynomial.parse(
            "(declare-const n Int) (assert (> n 0)) " +
                "(assert (= (* n n) 1461501637330902918203684832716283019655932542976))",
            allowIntegers = true,
        ).integerSource()

        val execution = OpenTheoryPipeline.execute(
            source.pipelineRequest(),
            NonlinearIntegerTheoryParams(maximumMoves = 5_000),
            FiniteEngine.ALNS,
        )

        val witness = assertIs<OpenTheoryResult.Sat>(execution.result).assignment
        assertEquals("1208925819614629174706176", witness.intValue(0))
    }

    @Test
    fun `Boolean invocation assumptions should stay local to the source call`() {
        val source = SmtLibPolynomial.parse(
            "(declare-const n Int) (declare-const p Bool) (assert (= (* n n) 4)) (assert p)",
            allowIntegers = true,
        ).integerSource()
        val rejected = NonlinearIntegerTheoryParams(
            polynomial = PolynomialTheoryParams(
                strategy = PolynomialStrategyParams(assumptions = Assumptions.None.withBool(0, false)),
            ),
        )

        val conditioned = OpenTheoryPipeline.execute(source.pipelineRequest(), rejected, FiniteEngine.BACKTRACK)
        val fresh = OpenTheoryPipeline.execute(source.pipelineRequest(), engine = FiniteEngine.BACKTRACK)

        assertIs<OpenTheoryResult.Unsat>(conditioned.result)
        assertTrue(assertIs<OpenTheoryResult.Sat>(fresh.result).assignment.boolValue(0))
    }

    @Test
    fun `native work charges should stay cumulative across heuristic callbacks`() {
        val source = SmtLibPolynomial.parse(
            "(declare-const n Int) (assert (= (* n n) 2))",
            allowIntegers = true,
        ).integerSource()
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
        val input = SmtLibPolynomial.parse(
            "(declare-const x Int) (declare-const y Int) (assert (= x 3)) (assert (= (* x y) 21))",
            allowIntegers = true,
        ).integerSource()
        val request = input.pipelineRequest()
        val params = NonlinearIntegerTheoryParams(
            polynomial = PolynomialTheoryParams(
                strategy = PolynomialStrategyParams(assumptions = Assumptions(ints = mapOf(0 to 3L, 1 to 7L))),
            ),
        )

        for (engine in listOf(FiniteEngine.MIXED, FiniteEngine.LOCAL_SEARCH)) {
            val execution = OpenTheoryPipeline.execute(request, params, engine, 4)

            val sat = assertIs<OpenTheoryResult.Sat>(execution.result)
            assertEquals("3", sat.assignment.intValue(0))
            assertEquals("7", sat.assignment.intValue(1))
            assertEquals(4, sat.stats.portfolio.arms.size)
        }
    }

    @Test
    fun `shared integer branching should refute fractional nonlinear real relaxations`() {
        val sources = listOf(
            "(declare-const n Int) (assert (= (* n n n) 2))",
            "(declare-const x Int) (declare-const y Int) " +
                "(assert (and (>= x 0) (>= y 0) (= (+ (* x x) (* y y)) 6)))",
            "(declare-const n Int) (declare-const p Bool) " +
                "(assert (or (and p (= (* n n) 5)) (and (not p) (= (* n n n) 2))))",
        ).map { smt ->
            SmtLibPolynomial.parse(smt, allowIntegers = true).integerSource()
        }

        for (source in sources) {
            for (engine in listOf(FiniteEngine.BACKTRACK, FiniteEngine.FIXED, FiniteEngine.MIXED)) {
                val execution = OpenTheoryPipeline.execute(source.pipelineRequest(), engine = engine)

                assertIs<OpenTheoryResult.Unsat>(execution.result)
            }
        }
    }

    @Test
    fun `shared integer branching should refute wide arbitrary precision fractional relaxations`() {
        val source = SmtLibPolynomial.parse(
            "(declare-const n Int) (assert (= (* n n) 10000000000000000000000000000000000000001))",
            allowIntegers = true,
        ).integerSource()

        val execution = OpenTheoryPipeline.execute(source.pipelineRequest(), engine = FiniteEngine.MIXED)

        assertIs<OpenTheoryResult.Unsat>(execution.result)
    }

    @Test
    fun `unresolved branches after node budget exhaustion should remain unknown`() {
        val sources = listOf(
            "(declare-const n Int) (assert (= (* n n n) 2))" to 1L,
            "(declare-const x Int) (declare-const y Int) " +
                "(assert (and (>= x 0) (>= y 0) (= (+ (* x x) (* y y)) 6)))" to 1L,
            "(declare-const x Int) (declare-const y Int) (assert (= (* 2 (* x x)) (+ (* 2 (* y y)) 1)))" to 6L,
        )

        for ((smt, limit) in sources) {
            val source = SmtLibPolynomial.parse(smt, allowIntegers = true).integerSource()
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
    fun `shared integer branching should find checked witnesses across fractional relaxations`() {
        val mixed = SmtLibPolynomial.parse(
            "(declare-const n Int) (declare-const r Real) " +
                "(assert (and (>= n 1) (>= (* n n) 2) (= (* r r) (+ (to_real n) 0.5))))",
            allowIntegers = true,
        ).integerSource()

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
        val source = SmtLibPolynomial.parse(
            "(declare-const n Int) (assert (= (* n n n) 2))",
            allowIntegers = true,
        ).integerSource()
        val search = NonlinearIntegerBnbSearch(
            source = source,
            pins = PolynomialCondition(),
            polynomial = PolynomialTheoryParams(),
            maxNodes = 64L,
            external = ExecutionControl.Never,
            nodeAllowance = null,
            buildSample = { assignment, ints ->
                Sample(
                    assignment.bools,
                    LongArray(ints.size) { ints[it].toLongExact() },
                    doubleArrayOf(),
                    exactInts = ints,
                )
            },
            onProgress = { _, _, _ -> },
        )

        search.use { bnb ->
            val first = bnb.runSlice(ExecutionControl.Never, Long.MAX_VALUE, 1L)
            assertNull(first)
            val workAfterFirst = bnb.work
            assertTrue(workAfterFirst > 0L)

            var terminal: SolveResult? = null
            var slices = 1
            while (terminal == null && slices < 100) {
                slices++
                terminal = bnb.runSlice(ExecutionControl.Never, Long.MAX_VALUE, 1L)
            }
            assertIs<SolveResult.Unsat>(terminal)
            assertTrue(bnb.work >= workAfterFirst)
        }
    }

    @Test
    fun `already funded node should resume after slice pause when node allowance is exhausted`() {
        val source = SmtLibPolynomial.parse(
            "(declare-const n Int) (assert (= (* n n) 4))",
            allowIntegers = true,
        ).integerSource()
        val budget = NodeBudget(1L)
        val search = NonlinearIntegerBnbSearch(
            source = source,
            pins = PolynomialCondition(),
            polynomial = PolynomialTheoryParams(),
            maxNodes = 1L,
            external = ExecutionControl.Never,
            nodeAllowance = budget.allowance,
            buildSample = { assignment, ints ->
                Sample(
                    assignment.bools,
                    LongArray(ints.size) { ints[it].toLongExact() },
                    doubleArrayOf(),
                    exactInts = ints,
                )
            },
            onProgress = { _, _, _ -> },
        )

        search.use { bnb ->
            var terminal: SolveResult? = null
            var slices = 0
            while (terminal == null && slices < 100) {
                slices++
                terminal = bnb.runSlice(ExecutionControl.Never, Long.MAX_VALUE, 1L)
            }
            val sat = assertIs<SolveResult.Sat>(terminal)
            val value = sat.assignment.exactIntValue(0)
            assertEquals(parseBigInt("4"), value * value)
            assertEquals(1L, budget.spent)
        }
    }
}
