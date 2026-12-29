package com.eignex.klause.solver.pipeline.integer

import com.eignex.klause.formats.smtlib.SmtLibPolynomial
import com.eignex.klause.formats.smtlib.integerSource
import com.eignex.klause.portfolio.PortfolioWorkerSlot
import com.eignex.klause.result.SolveResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solver.open.NonlinearIntegerTheoryParams
import com.eignex.klause.solver.open.PolynomialTheoryParams
import com.eignex.klause.solver.open.pipelineRequest
import com.eignex.klause.solver.plan.ExecutionStrategy
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class NonlinearIntegerInvocationTest {
    @Test
    fun `a guide that spends its arithmetic allowance should finish the worker`() {
        val source = SmtLibPolynomial.parse("(declare-const n Int) (assert (= (* n n n) 2))").integerSource()
        val params = NonlinearIntegerTheoryParams(polynomial = PolynomialTheoryParams(maximumWork = 128),
            maximumMoves = 1024)
        val invocation = NonlinearIntegerInvocation(source.pipelineRequest(), params, FiniteEngine.LOCAL_SEARCH)
        PortfolioWorkerSlot(0, 1L, ExecutionControl.Never, null, 1, emptySet()).use { slot ->
            invocation.worker(ExecutionStrategy.LOCAL_SEARCH, slot).use { worker ->
                assertNotNull(worker.newResumableSolve()).use { search ->
                    val result = search.runSlice(ExecutionControl.Never, Long.MAX_VALUE, 64L)

                    assertEquals(TerminationReason.BudgetExhausted, assertIs<SolveResult.Unknown>(result).reason)
                    assertTrue(search.isDone)
                }
            }
        }
    }
}
