package com.eignex.klause.solver.pipeline.transcendental

import com.eignex.klause.arithmetic.polynomial.AlgebraicArithmetic
import com.eignex.klause.ir.PolynomialExpression
import com.eignex.klause.ir.PolynomialRelation
import com.eignex.klause.ir.SourceBoolId
import com.eignex.klause.ir.SourceRealId
import com.eignex.klause.ir.TranscendentalExpression
import com.eignex.klause.ir.TranscendentalFormula
import com.eignex.klause.ir.TranscendentalFunction
import com.eignex.klause.ir.TranscendentalProblem
import com.eignex.klause.result.SolveResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solver.incumbent.Candidate
import com.eignex.klause.solver.incumbent.EngineInvocation
import com.eignex.klause.solver.incumbent.ModelIdentity
import com.eignex.klause.solver.incumbent.Verification
import com.eignex.klause.solver.open.OpenTheoryResult
import com.eignex.klause.solver.open.TranscendentalTheoryParams
import com.eignex.klause.solver.pipeline.polynomial.polynomialWitnessVerifier
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.plan.prepareTranscendentalExecutionPlan
import com.eignex.klause.theory.transcendental.TranscendentalWitness
import com.eignex.klause.util.ArithmeticBudget
import com.eignex.klause.util.ExactRealExpression
import com.eignex.klause.util.ExactRealFunction
import com.eignex.klause.util.ExactRealValue
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.shl
import com.eignex.util.numbers.times
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs
import kotlin.test.assertNull
import kotlin.test.assertTrue

class NonlinearRealWorkerAdapterTest {
    @Test
    fun `unresolved numeric root should keep its charges across slices`() {
        val x = TranscendentalExpression.Variable(SourceRealId(0))
        val exp = TranscendentalExpression.Function(TranscendentalFunction.EXP, x)
        val source = TranscendentalProblem(
            TranscendentalFormula.Atom(
                TranscendentalExpression.Sum(listOf(exp, x)),
                PolynomialRelation.EQ,
                TranscendentalExpression.Constant(PolynomialExpression.Constant.of(BIG_ZERO)),
            ),
            emptyMap(),
            mapOf("x" to 0),
            emptyMap(),
        )
        val params = TranscendentalTheoryParams(maximumWork = 100_000L, maximumDepth = 1)
        val adapter = backtrackWorker(source, params)

        val sliced = adapter.completeHandle().use { handle ->
            assertNull(handle.runSlice(ExecutionControl.Never, Long.MAX_VALUE, 1))
            assertTrue(adapter.nativeWork > 0)
            assertIs<SolveResult.Unknown>(handle.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1))
        }
        val unsliced = backtrackWorker(source, params).use {
            it.execute()
        }

        assertIs<OpenTheoryResult.Unknown>(unsliced.result)
        assertEquals(unsliced.workSpent, adapter.nativeWork)
        assertEquals(unsliced.result.stats.search.nodes, sliced.stats.search.nodes)
        adapter.close()
    }

    @Test
    fun `closing an unused source worker should prevent opening a traversal`() {
        val adapter = backtrackWorker(trueFormula())
        adapter.close()

        assertFailsWith<IllegalStateException> { adapter.completeHandle() }
        assertEquals(0L, adapter.nativeWork)
    }

    @Test
    fun `sliced refuted Boolean branch should keep its feasible sibling`() {
        val source = assertedBoolean()
        val adapter = backtrackWorker(source)

        val sliced = adapter.completeHandle().use { handle ->
            assertNull(handle.runSlice(ExecutionControl.Never, Long.MAX_VALUE, 1))
            val spent = adapter.nativeWork
            assertTrue(spent > 0)
            val result = assertIs<SolveResult.Sat>(handle.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1))
            assertTrue(adapter.nativeWork >= spent)
            result
        }
        val unsliced = backtrackWorker(source)
        val result = unsliced.execute()

        assertEquals(true, sliced.assignment.boolValue(0))
        assertIs<OpenTheoryResult.Sat>(result.result)
        assertEquals(result.workSpent, adapter.nativeWork)
        assertEquals(result.result.stats.search.nodes, sliced.stats.search.nodes)
    }

    @Test
    fun `zero slice should spend no arithmetic before a later slice`() {
        val adapter = backtrackWorker(trueFormula())

        adapter.completeHandle().use { handle ->
            assertNull(handle.runSlice(ExecutionControl.Never, Long.MAX_VALUE, 0))
            assertEquals(0L, adapter.nativeWork)
            assertIs<SolveResult.Sat>(handle.runSlice(ExecutionControl.Never, Long.MAX_VALUE, 1))
        }
    }

    @Test
    fun `lifetime cancellation should finish rather than pause an active handle`() {
        val adapter = backtrackWorker(trueFormula())

        adapter.completeHandle().use { handle ->
            val result = assertIs<SolveResult.Unknown>(handle.runSlice(ExecutionControl { true }, Long.MAX_VALUE, 1))
            assertEquals(TerminationReason.Cancelled, result.reason)
            assertIs<SolveResult.Unknown>(handle.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1))
            assertTrue(handle.isDone)
        }
        assertEquals(0L, adapter.nativeWork)
    }

    @Test
    fun `closing a pending handle should reject resumption without native work`() {
        val adapter = backtrackWorker(trueFormula())
        val handle = adapter.completeHandle()

        handle.close()
        handle.close()

        assertFailsWith<IllegalStateException> { handle.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1) }
        assertEquals(0L, adapter.nativeWork)
    }

    @Test
    fun `published point should survive close but not cross invocation ownership`() {
        val source = assertedBoolean()
        val identity = ModelIdentity.of(source)
        val binding = EngineInvocation(source.prepareTranscendentalExecutionPlan(), identity)
        val adapter = TranscendentalWorkerAdapter(
            source,
            TranscendentalTheoryParams(),
            FiniteEngine.BACKTRACK,
            binding,
        )
        val sample = adapter.completeHandle().use { handle ->
            assertIs<SolveResult.Sat>(handle.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1)).assignment
        }
        adapter.close()
        val foreign = EngineInvocation(source.prepareTranscendentalExecutionPlan(), identity)

        val accepted = polynomialWitnessVerifier(binding, ExecutionControl.Never).verify(Candidate(sample, null))
        val rejected = polynomialWitnessVerifier(foreign, ExecutionControl.Never).verify(Candidate(sample, null))

        assertIs<Verification.Accepted<*, *>>(accepted)
        assertIs<Verification.Rejected>(rejected)
        assertEquals(true, sample.boolValue(0))
    }

    @Test
    fun `separate workers should keep separate conditions and arithmetic costs`() {
        val source = assertedBoolean()
        val params = TranscendentalTheoryParams()
        val first = backtrackWorker(source, params)
        val second = TranscendentalWorkerAdapter(
            source,
            params.copy(
                strategy = params.strategy.copy(
                    assumptions = Assumptions.None.withBool(0, false),
                ),
            ),
            FiniteEngine.BACKTRACK,
        )

        val feasible = first.execute()
        val spent = first.nativeWork
        val refuted = second.execute()

        assertIs<OpenTheoryResult.Sat>(feasible.result)
        assertIs<OpenTheoryResult.Unsat>(refuted.result)
        assertEquals(spent, first.nativeWork)
        assertTrue(second.nativeWork > 0)
    }

    @Test
    fun `witness capture should bound symbolic display approximation by caller work budget`() {
        val source = TranscendentalProblem(
            TranscendentalFormula.Constant(true),
            emptyMap(),
            mapOf("x" to 0),
            emptyMap(),
        )
        val expMillion = ExactRealValue(
            ExactRealExpression.Function(
                ExactRealFunction.EXP,
                ExactRealExpression.Algebraic(AlgebraicArithmetic().rational(BigFraction.ofLong(1_000_000L))),
            ),
        )
        val witness = TranscendentalWitness(BooleanArray(0), emptyList(), listOf(expMillion), listOf(expMillion))
        val budget = ArithmeticBudget(ExecutionControl.Never, 500L)
        val sample = backtrackWorker(source, TranscendentalTheoryParams(cancellation = budget)).use { adapter ->
            adapter.capture(witness)
        }

        assertTrue(sample.approximateRealValue(0).isNaN())
        assertEquals(listOf(expMillion), sample.symbolicReals)
    }

    @Test
    fun `default transcendental theory params should solve beyond former bit cap`() {
        val scale = BIG_ONE shl 65_536
        val rhs = ((BIG_ONE shl 65_535) * bigIntOf(5L)) + BIG_ONE
        val source = TranscendentalProblem(
            TranscendentalFormula.Atom(
                TranscendentalExpression.Product(
                    listOf(
                        TranscendentalExpression.Constant(PolynomialExpression.Constant.of(scale)),
                        TranscendentalExpression.Function(
                            TranscendentalFunction.EXP,
                            TranscendentalExpression.Constant(PolynomialExpression.Constant.of(BIG_ONE)),
                        ),
                    ),
                ),
                PolynomialRelation.GT,
                TranscendentalExpression.Constant(PolynomialExpression.Constant.of(rhs)),
            ),
            emptyMap(),
            emptyMap(),
            emptyMap(),
        )

        val execution = backtrackWorker(source).use { it.execute() }

        assertIs<OpenTheoryResult.Sat>(execution.result)
    }

    private fun trueFormula() =
        TranscendentalProblem(TranscendentalFormula.Constant(true), emptyMap(), emptyMap(), emptyMap())

    private fun assertedBoolean() = TranscendentalProblem(
        TranscendentalFormula.BooleanVariable(SourceBoolId(0)),
        emptyMap(),
        emptyMap(),
        mapOf("b" to 0),
    )

    private fun backtrackWorker(
        source: TranscendentalProblem,
        params: TranscendentalTheoryParams = TranscendentalTheoryParams(),
    ) = TranscendentalWorkerAdapter(source, params, FiniteEngine.BACKTRACK)
}
