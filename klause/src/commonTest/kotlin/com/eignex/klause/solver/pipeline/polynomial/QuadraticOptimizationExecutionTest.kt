package com.eignex.klause.solver.pipeline.polynomial

import com.eignex.klause.arithmetic.polynomial.AlgebraicArithmetic
import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.selector.IndomainMin
import com.eignex.klause.engine.InstructionSlicedSearch
import com.eignex.klause.engine.SearchEvent
import com.eignex.klause.engine.SliceAllowance
import com.eignex.klause.intColumns
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.OptimalityTolerance
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.QuadraticObjectiveSpec
import com.eignex.klause.ir.QuadraticObjectiveTerm
import com.eignex.klause.ir.QuadraticVariable
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SourceBoolId
import com.eignex.klause.ir.SourceFormat
import com.eignex.klause.ir.SourceSemantics
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.localsearch.LocalSearchParams
import com.eignex.klause.realProblem
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solver.open.PolynomialStrategyParams
import com.eignex.klause.solver.open.PolynomialTheoryParams
import com.eignex.klause.solver.open.PolynomialTheoryRequest
import com.eignex.klause.solver.open.QuadraticIncumbentPublication
import com.eignex.klause.solver.open.pipelineRequest
import com.eignex.klause.solver.open.resolvedModel
import com.eignex.klause.solver.pipeline.linear.OpenTheoryPipeline
import com.eignex.klause.solver.plan.ExecutionStrategy
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.result.QuadraticClaim
import com.eignex.klause.solver.result.QuadraticOptimizationResult
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.RationalPolynomial
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import kotlin.coroutines.cancellation.CancellationException
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertSame
import kotlin.test.assertTrue

class QuadraticOptimizationExecutionTest {
    @Test
    fun `quadratic workers should apply a mapped gap while retaining source semantics`() {
        for (engine in listOf(FiniteEngine.BACKTRACK, FiniteEngine.MIXED)) {
            val source = booleanBesideUnitReal(gap = SemanticRational.of(bigIntOf(1), bigIntOf(10)))
            val original = source.pipelineRequest()
            val request = PolynomialTheoryRequest(original.problem, original.preparedPlan,
                gapTolerance = OptimalityTolerance(SemanticRational.ONE))

            val execution = OpenTheoryPipeline.minimize(request, realMinusBooleanSquare(), smallestValueFirst(), engine)

            assertTrue(assertIs<QuadraticOptimizationResult.Optimal>(execution.result).gapClosed)
            assertSame(source.semantics, execution.semantics)
        }
    }

    @Test
    fun `a quadratic incumbent should stop at the declared gap against a global box bound`() {
        for ((sense, engine) in ObjectiveSense.entries.flatMap { sense ->
            listOf(FiniteEngine.BACKTRACK, FiniteEngine.MIXED).map { sense to it }
        }) {
            val sign = if (sense == ObjectiveSense.MINIMIZE) 1L else -1L
            val request = booleanBesideUnitReal(gap = SemanticRational.ONE).pipelineRequest()
            val objective = realMinusBooleanSquare(sign)

            val result = OpenTheoryPipeline.minimize(request, objective, smallestValueFirst(), engine, sense).result

            val optimum = assertIs<QuadraticOptimizationResult.Optimal>(result)
            assertTrue(optimum.gapClosed)
            if (engine == FiniteEngine.BACKTRACK) assertEquals(BigFraction.ZERO, optimum.incumbent.value.rational)
            assertEquals(BigFraction.ofLong(-sign), optimum.bound.value.rational)
            assertEquals(QuadraticClaim.Bound, optimum.certificate.claim)
        }
    }

    @Test
    fun `exact quadratic optimization should explore past a declared positive gap`() {
        val source = booleanBesideUnitReal(gap = SemanticRational.ONE, feasibility = SourceTolerance())

        val result = backtrack(source.pipelineRequest(), realMinusBooleanSquare()).result

        val optimum = assertIs<QuadraticOptimizationResult.Optimal>(result)
        assertEquals(false, optimum.gapClosed)
        assertEquals(BigFraction.MINUS_ONE, optimum.incumbent.value.rational)
        assertEquals(BigFraction.MINUS_ONE, optimum.bound.value.rational)
    }

    @Test
    fun `quadratic finite preparation should open the selected source deduction`() {
        var opened = 0
        val request = observedClauseRequest { opened++ }

        val result = backtrack(request, squares(realVariable())).result

        val optimum = assertIs<QuadraticOptimizationResult.Optimal>(result)
        assertEquals(true, optimum.incumbent.sample.boolValue(0))
        assertTrue(opened > 0)
    }

    @Test
    fun `continuous rational optimum should be published with a matching exact bound`() {
        val x = realVariable()
        val objective = QuadraticObjectiveSpec(
            listOf(
                QuadraticObjectiveTerm(SemanticRational.ONE, x, x),
                QuadraticObjectiveTerm(SemanticRational.ofLong(-1), x),
            ),
        )

        val execution = backtrack(realProblem().pipelineRequest(), objective)

        val optimum = assertIs<QuadraticOptimizationResult.Optimal>(execution.result)
        assertEquals(BigFraction.ofLong(-1) * BigFraction.ofLong(4).reciprocal(), optimum.incumbent.value.rational)
        assertEquals(0, AlgebraicArithmetic().compare(optimum.incumbent.value, optimum.bound.value))
    }

    @Test
    fun `strict source boundary should publish an unattained infimum with a feasible incumbent`() {
        val request = irRealRequest("(declare-const x Real) (assert (> x 0)) (check-sat)")

        val execution = backtrack(request, squares(realVariable()))

        val infimum = assertIs<QuadraticOptimizationResult.UnattainedLimit>(execution.result)
        assertEquals(BigFraction.ZERO, infimum.bound.value.rational)
        assertTrue(infimum.bound.strict)
        assertTrue(AlgebraicArithmetic().sign(infimum.incumbent.value) > 0)
    }

    @Test
    fun `maximization should keep source objective direction and exact values`() {
        val objective = squares(realVariable(), weight = -1)

        val execution = backtrack(realProblem().pipelineRequest(), objective, ObjectiveSense.MAXIMIZE)

        val optimum = assertIs<QuadraticOptimizationResult.Optimal>(execution.result)
        assertEquals(ObjectiveSense.MAXIMIZE, optimum.sense)
        assertEquals(BigFraction.ZERO, optimum.incumbent.value.rational)
    }

    @Test
    fun `zero native allowance should not publish an optimization certificate`() {
        val source = realProblem(realLower = doubleArrayOf(0.0), realUpper = doubleArrayOf(1.0))
        val params = PolynomialTheoryParams(maximumWork = 0)

        val execution = OpenTheoryPipeline.minimize(
            source.pipelineRequest(), squares(realVariable()), params, FiniteEngine.MIXED,
        )

        assertEquals(
            TerminationReason.BudgetExhausted,
            assertIs<QuadraticOptimizationResult.Unknown>(execution.result).reason,
        )
        assertEquals(0L, execution.nativeWork)
    }

    @Test
    fun `local optimization should keep a source incumbent without promoting its neighborhood proof`() {
        val source = realProblem(realLower = doubleArrayOf(-2.0), realUpper = doubleArrayOf(2.0))
        val params = PolynomialTheoryParams(strategy = heuristicStrategy(maxFlips = 2))

        val execution = OpenTheoryPipeline.minimize(
            source.pipelineRequest(), squares(realVariable(), weight = -1), params, FiniteEngine.LOCAL_SEARCH,
        )

        assertIs<QuadraticOptimizationResult.BestFound>(execution.result)
    }

    @Test
    fun `algebraic optimum should keep its exact root after a later cancelled invocation`() {
        val source = positiveRootOfTwo()
        val objective = QuadraticObjectiveSpec(listOf(QuadraticObjectiveTerm(SemanticRational.ONE, realVariable())))

        val execution = backtrack(source, objective)
        val cancelled = OpenTheoryPipeline.minimize(
            source,
            objective,
            PolynomialTheoryParams(cancellation = ExecutionControl { true }),
        )

        val optimum = assertIs<QuadraticOptimizationResult.Optimal>(execution.result)
        assertEquals(0, AlgebraicArithmetic().signAt(RationalPolynomial.of(-2, 0, 1), optimum.incumbent.value))
        assertTrue(AlgebraicArithmetic().sign(optimum.incumbent.value) > 0)
        assertEquals(
            TerminationReason.Cancelled,
            assertIs<QuadraticOptimizationResult.Unknown>(cancelled.result).reason,
        )
    }

    @Test
    fun `exhausted heuristic should keep a global box bound without a feasibility claim`() {
        val source = realProblem(realLower = doubleArrayOf(-2.0), realUpper = doubleArrayOf(2.0))
        val params = PolynomialTheoryParams(
            strategy = PolynomialStrategyParams(
                localSearch = LocalSearchParams(randomSeed = 0L, maxFlips = 0),
            ),
        )

        val execution = OpenTheoryPipeline.minimize(
            source.pipelineRequest(), squares(realVariable(), weight = -1), params, FiniteEngine.LOCAL_SEARCH,
        )

        val unknown = assertIs<QuadraticOptimizationResult.Unknown>(execution.result)
        assertEquals(BigFraction.ofLong(-4), unknown.bound?.value?.rational)
        assertEquals(0.0, unknown.stats.ls.moves.sum)
    }

    @Test
    fun `private worker cancellation should keep a checked incumbent without an optimum certificate`() {
        val source = realProblem(realLower = doubleArrayOf(-1.0), realUpper = doubleArrayOf(1.0))
        var cancelled = false
        val params = PolynomialTheoryParams(
            strategy = PolynomialStrategyParams(
                backtrack = BacktrackParams(
                    randomSeed = 0L,
                    cancellation = ExecutionControl { cancelled },
                    onEvent = { if (it is SearchEvent.Incumbent) cancelled = true },
                ),
            ),
        )

        val execution = OpenTheoryPipeline.minimize(
            source.pipelineRequest(), squares(realVariable()), params, FiniteEngine.BACKTRACK,
        )

        val result = assertIs<QuadraticOptimizationResult.BestFound>(execution.result)
        assertEquals(TerminationReason.Cancelled, result.reason)
        assertEquals(BigFraction.ZERO, result.incumbent.value.rational)
    }

    @Test
    fun `alternative source equalities should not become unconditional objective fixings`() {
        val source = irRealRequest("(declare-const x Real) (assert (or (= x 1) (= x 2))) (check-sat)")

        val execution = backtrack(source, squares(realVariable()))

        val result = assertIs<QuadraticOptimizationResult.Optimal>(execution.result)
        assertEquals(BigFraction.ONE, result.incumbent.value.rational)
    }

    @Test
    fun `sliced quadratic traversal should preserve exact completion and native accounting`() {
        val source = realProblem(
            intDomains = arrayOf(IntDomain(0, 2)),
            realLower = doubleArrayOf(-2.0),
            realUpper = doubleArrayOf(3.0),
        )
        val objective = squares(realVariable())
        val request = source.pipelineRequest()
        val params = PolynomialTheoryParams()
        val whole = OpenTheoryPipeline.minimize(request, objective, params, FiniteEngine.BACKTRACK)
        val native = QuadraticNativeScope(params)
        val adapter = minimizingAdapter(request, objective, params, native, FiniteEngine.BACKTRACK)
        val worker = adapter.worker(ExecutionStrategy.COMPLETE)
        val handle = assertIs<QuadraticPortfolioSearch>(worker.newResumableSearch { Double.POSITIVE_INFINITY })
        var slices = 0

        while (!handle.isDone && slices++ < 4096) handle.runSlice(ExecutionControl.Never, Long.MAX_VALUE, 1) { }
        val result = assertIs<QuadraticOptimizationResult.Optimal>(assertNotNull(handle.completion))
        handle.close()
        adapter.close()

        assertTrue(slices > 1)
        assertEquals(BigFraction.ZERO, result.incumbent.value.rational)
        assertEquals(whole.nativeWork, native.work)
        assertEquals(whole.polynomialStats, native.polynomialStats)
        assertTrue(handle.isDone)
    }

    @Test
    fun `quadratic neighborhood preparation should be charged once before its first repair`() {
        val request = realProblem(realLower = doubleArrayOf(-2.0), realUpper = doubleArrayOf(3.0)).pipelineRequest()
        val objective = squares(realVariable())
        val params = PolynomialTheoryParams()
        val native = QuadraticNativeScope(params)
        val adapter = minimizingAdapter(request, objective, params, native, FiniteEngine.ALNS)
        val handle = assertIs<InstructionSlicedSearch>(
            adapter.worker(ExecutionStrategy.ALNS).newResumableSearch { Double.POSITIVE_INFINITY },
        )

        handle.runSlice(SliceAllowance(ExecutionControl.Never, Long.MAX_VALUE, instructions = 0)) { }
        val preparation = handle.chargedInstructions
        val nativePreparation = native.work
        handle.runSlice(SliceAllowance(ExecutionControl.Never, Long.MAX_VALUE, instructions = 0)) { }
        handle.close()
        adapter.close()

        assertTrue(preparation > 0)
        assertEquals(preparation, handle.chargedInstructions)
        assertEquals(nativePreparation, native.work)
        assertEquals(0.0, handle.stats.ls.moves.sum)
    }

    @Test
    fun `a neighborhood repair longer than its turn should go on in later turns`() {
        val source = realProblem(
            intDomains = arrayOf(IntDomain(0, 2), IntDomain(0, 2)),
            realLower = doubleArrayOf(-2.0),
            realUpper = doubleArrayOf(3.0),
        )

        // The incumbent of the first repair is optimal, so the next three release one, one and all coordinates.
        fun repaired() = repairingHandle(source, squares(realVariable()), repairs = 4)
        val whole = repaired()
        val sliced = repaired()
        var turns = 0

        whole.use {
            it.runSlice(SliceAllowance(ExecutionControl.Never, Long.MAX_VALUE, instructions = Long.MAX_VALUE)) { }
        }
        sliced.use { while (!it.isDone && turns++ < 4096) it.runSlice(shortTurn()) { } }

        for (handle in listOf(whole, sliced)) {
            val completion = assertIs<QuadraticPortfolioSearch>(handle).completion
            assertEquals(BigFraction.ZERO,
                assertIs<QuadraticOptimizationResult.WithIncumbent>(completion).incumbent.value.rational)
        }
        assertEquals(whole.stats.ls.moves.sum, sliced.stats.ls.moves.sum)
        assertTrue(turns > sliced.stats.ls.moves.sum)
    }

    @Test
    fun `a better point of a paused repair should be published before the repair ends`() {
        val source = intColumns(IntDomain(0, 20))
        val handle = repairingHandle(source, squares(integerVariable(), weight = -1), repairs = 2)
        var turns = 0
        var publishedEarly = false

        handle.use {
            while (!it.isDone && turns++ < 4096) {
                val finished = it.stats.ls.moves.sum
                var published = false
                it.runSlice(shortTurn()) { published = true }
                if (published && it.stats.ls.moves.sum == finished) publishedEarly = true
            }
        }

        assertTrue(publishedEarly)
    }

    @Test
    fun `parallel algebraic optimum should keep its accepted publication identity`() {
        val source = positiveRootOfTwo()
        val objective = QuadraticObjectiveSpec(listOf(QuadraticObjectiveTerm(SemanticRational.ONE, realVariable())))
        val published = mutableListOf<QuadraticIncumbentPublication>()

        val params = PolynomialTheoryParams(
            strategy = PolynomialStrategyParams(
                localSearch = LocalSearchParams(randomSeed = 0L, maxFlips = 0),
                alnsIterations = 0,
            ),
        )
        val execution = OpenTheoryPipeline.minimize(
            source,
            objective,
            params,
            FiniteEngine.MIXED,
            ObjectiveSense.MINIMIZE,
            2,
            onAccepted = { published += it },
        )
        val result = assertIs<QuadraticOptimizationResult.Optimal>(execution.result)

        assertEquals(1, published.size)
        assertSame(published.single(), execution.acceptedIncumbent)
        assertSame(published.single().incumbent.sample, result.incumbent.sample)
        assertSame(published.single().incumbent.value, result.incumbent.value)
        assertEquals(0, AlgebraicArithmetic().signAt(RationalPolynomial.of(-2, 0, 1), result.incumbent.value))
    }

    @Test
    fun `cancellation exception from exact publication should propagate after cleanup`() {
        val request = realProblem(realLower = doubleArrayOf(-2.0), realUpper = doubleArrayOf(3.0)).pipelineRequest()
        val objective = squares(realVariable())
        val expected = CancellationException("publication cancelled")

        val failure = assertFailsWith<CancellationException> {
            OpenTheoryPipeline.minimize(
                request,
                objective,
                PolynomialTheoryParams(),
                FiniteEngine.FIXED,
                ObjectiveSense.MINIMIZE,
                1,
                onAccepted = { throw expected },
            )
        }
        val later = OpenTheoryPipeline.minimize(request, objective, engine = FiniteEngine.FIXED)

        assertSame(expected, failure)
        assertIs<QuadraticOptimizationResult.Optimal>(later.result)
    }

    // One Boolean beside a real in the unit interval. A zero `feasibility` tolerance selects exact mode.
    private fun booleanBesideUnitReal(
        gap: SemanticRational,
        feasibility: SourceTolerance = SourceTolerance(SemanticRational.ONE),
    ) = Problem(1, 0, emptyArray(), emptyArray(), numRealVars = 1,
        realLower = doubleArrayOf(0.0), realUpper = doubleArrayOf(1.0),
        semantics = SourceSemantics(SourceFormat.IR, feasibilityTolerance = feasibility,
            optimalityTolerance = OptimalityTolerance(gap)).resolve())

    private fun realMinusBooleanSquare(sign: Long = 1L): QuadraticObjectiveSpec {
        val b = QuadraticVariable.Bool(SourceBoolId(0))
        return QuadraticObjectiveSpec(squares(b, weight = -sign).terms + squares(realVariable(), weight = sign).terms)
    }

    private fun positiveRootOfTwo() =
        irRealRequest("(declare-const x Real) (assert (and (= (* x x) 2) (> x 0))) (check-sat)")

    private fun smallestValueFirst() = PolynomialTheoryParams(
        strategy = PolynomialStrategyParams(backtrack = BacktrackParams(randomSeed = 0L, valueSelector = IndomainMin)),
    )

    private fun backtrack(
        request: PolynomialTheoryRequest,
        objective: QuadraticObjectiveSpec,
        sense: ObjectiveSense = ObjectiveSense.MINIMIZE,
    ) = OpenTheoryPipeline.minimize(request, objective, engine = FiniteEngine.BACKTRACK, sense = sense)

    private fun shortTurn() = SliceAllowance(ExecutionControl.Never, Long.MAX_VALUE, instructions = 1)

    private fun repairingHandle(
        source: Problem,
        objective: QuadraticObjectiveSpec,
        repairs: Int,
    ): InstructionSlicedSearch {
        val params = PolynomialTheoryParams(strategy = heuristicStrategy(Long.MAX_VALUE, alnsIterations = repairs))
        val adapter = minimizingAdapter(
            source.pipelineRequest(), objective, params, QuadraticNativeScope(params), FiniteEngine.ALNS,
        )
        return assertIs<InstructionSlicedSearch>(
            adapter.worker(ExecutionStrategy.ALNS).newResumableSearch { Double.POSITIVE_INFINITY },
        )
    }

    private fun minimizingAdapter(
        request: PolynomialTheoryRequest,
        objective: QuadraticObjectiveSpec,
        params: PolynomialTheoryParams,
        native: QuadraticNativeScope,
        engine: FiniteEngine,
    ) = NonlinearRealWorkerAdapter.Quadratic(
        request, request.resolvedModel(), objective, ObjectiveSense.MINIMIZE, params, native, engine,
    )
}
