package com.eignex.klause.solver.pipeline.integer

import com.eignex.klause.formats.smtlib.SmtLibPolynomial
import com.eignex.klause.formats.smtlib.integerSource
import com.eignex.klause.portfolio.PortfolioWorkerSlot
import com.eignex.klause.portfolio.StrategyArmSpec
import com.eignex.klause.result.SolveResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solver.open.OpenTheoryResult
import com.eignex.klause.solver.open.pipelineRequest
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.theory.NonlinearIntegerTheoryParams
import com.eignex.klause.solver.theory.PolynomialStrategyParams
import com.eignex.klause.solver.theory.PolynomialTheoryParams
import com.eignex.klause.source.ExecutionStrategy
import com.eignex.klause.util.Cancellation
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class NonlinearIntegerInvocationTest {
    @Test
    fun `a work limit should interrupt pair expansion of distinct squares`() {
        val ids = 0 until 48
        val declarations = ids.joinToString(" ") { "(declare-const x$it Int)" }
        val terms = ids.joinToString(" ") { "(^ x$it 2)" }
        val source = SmtLibPolynomial.parse("$declarations (assert (distinct $terms))").integerSource()
        val limit = 600L
        var work = 0L
        val stop = ExecutionControl(Cancellation { work >= limit }, WorkMeter {
            assertTrue(work < limit)
            work += it
        })
        val params = NonlinearIntegerTheoryParams(PolynomialTheoryParams(cancellation = stop), maximumMoves = 1)
        val invocation = NonlinearIntegerInvocation(source.pipelineRequest(), params, FiniteEngine.LOCAL_SEARCH)

        val result = invocation.execute().result

        assertEquals(TerminationReason.Cancelled, assertIs<OpenTheoryResult.Unknown>(result).reason)
    }

    @Test
    fun `fixed source decisions should reach continuous completion despite guide Booleans`() {
        val source = SmtLibPolynomial.parse(
            "(declare-const x Int) (declare-const r Real) " +
                "(assert (or (= (* (to_real x) r) 4.0) (= (* (to_real x) r) 6.0)))",
        ).integerSource()
        val strategy = PolynomialStrategyParams(assumptions = Assumptions(ints = mapOf(0 to 2L)))
        val params = NonlinearIntegerTheoryParams(PolynomialTheoryParams(strategy = strategy), maximumMoves = 1)
        val invocation = NonlinearIntegerInvocation(source.pipelineRequest(), params, FiniteEngine.LOCAL_SEARCH)

        val result = invocation.execute().result

        val witness = assertIs<OpenTheoryResult.Sat>(result).assignment
        assertEquals("2", witness.intValue(0))
        assertTrue(witness.realValue(0) in setOf("2", "3"))
    }

    @Test
    fun `a guide that spends its arithmetic allowance should finish the worker`() {
        val inputs = listOf(
            "(declare-const n Int) (assert (= (* n n n) 2))",
            "(declare-const x Int) (declare-const y Int) (declare-const z Int) (assert (= (* x y z) 2))",
        )
        for (input in inputs) {
            val source = SmtLibPolynomial.parse(input).integerSource()
            val params = NonlinearIntegerTheoryParams(polynomial = PolynomialTheoryParams(maximumWork = 128),
                maximumMoves = 1024)
            val invocation = NonlinearIntegerInvocation(source.pipelineRequest(), params, FiniteEngine.LOCAL_SEARCH)
            PortfolioWorkerSlot(0, 1L, ExecutionControl.Never, null, 1, emptySet()).use { slot ->
                invocation.worker(StrategyArmSpec(ExecutionStrategy.LOCAL_SEARCH, "exact-nia"), slot).use { worker ->
                    assertNotNull(worker.newResumableSolve()).use { search ->
                        val result = search.runSlice(ExecutionControl.Never, Long.MAX_VALUE, 64L)

                        val unknown = assertIs<SolveResult.Unknown>(result, input)
                        assertEquals(TerminationReason.BudgetExhausted, unknown.reason)
                        assertTrue(search.isDone)
                    }
                }
            }
        }
    }
}
