package com.eignex.klause.solver.pipeline.integer

import com.eignex.klause.formats.smtlib.SmtLibPolynomial
import com.eignex.klause.formats.smtlib.integerSource
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solver.open.OpenTheoryResult
import com.eignex.klause.solver.open.pipelineRequest
import com.eignex.klause.solver.pipeline.linear.OpenTheoryPipeline
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.resources.NodeBudget
import com.eignex.klause.solver.theory.NonlinearIntegerTheoryParams
import com.eignex.klause.solver.theory.PolynomialTheoryParams
import com.eignex.klause.util.Cancellation
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import java.util.concurrent.ConcurrentHashMap
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertTrue

class NonlinearIntegerParallelTest {
    @Test
    fun `one core repeats the same charged search on the caller`() {
        val request = SmtLibPolynomial.parse(
            "(declare-const x Int) (assert (= (* x x) 4))",
        ).integerSource().pipelineRequest()
        val caller = Thread.currentThread()
        fun solve(): Pair<String, Long> {
            var charged = 0L
            val control = ExecutionControl(accounting = WorkMeter {
                assertTrue(Thread.currentThread() === caller)
                charged += it
            })
            val params = NonlinearIntegerTheoryParams(
                polynomial = PolynomialTheoryParams(cancellation = control),
            )
            val result = OpenTheoryPipeline.execute(request, params, FiniteEngine.FIXED, 1).result
            val witness = assertIs<OpenTheoryResult.Sat>(result).assignment.intValue(0)
            assertTrue(witness == "2" || witness == "-2")
            assertTrue(charged > 0L)
            return witness to charged
        }
        assertEquals(solve(), solve())
    }

    @Test
    fun `backtracking charges distinct child threads and joins them on cancellation`() {
        val source = SmtLibPolynomial.parse(
            "(declare-const x Int) (declare-const y Int) " +
                "(assert (and (>= x 1) (>= y 1) (= (* x x) (* 2 (* y y)))))",
        ).integerSource()
        val budget = NodeBudget(12)
        val threads = ConcurrentHashMap.newKeySet<Thread>()
        val control = ExecutionControl(
            Cancellation { threads.size >= 2 },
            WorkMeter {
                // Hold the first child briefly so the other can claim its sibling even on a busy host.
                if (budget.spent > 1 && threads.add(Thread.currentThread())) {
                    var polls = 0
                    while (threads.size < 2 && polls++ < 100_000) Thread.yield()
                }
            },
        )
        val params = NonlinearIntegerTheoryParams(
            polynomial = PolynomialTheoryParams(cancellation = control), nodeBudget = budget,
        )
        val result = OpenTheoryPipeline.execute(source.pipelineRequest(), params, FiniteEngine.BACKTRACK, 2).result
        assertEquals(TerminationReason.Cancelled, assertIs<OpenTheoryResult.Unknown>(result).reason)
        assertTrue(result.stats.portfolio.arms.isEmpty())
        assertEquals(2, threads.size)
        assertTrue(threads.all { it === Thread.currentThread() || !it.isAlive })
    }

    @Test
    fun `mixed search reuses the caller and at most one other thread for two cores`() {
        val source = SmtLibPolynomial.parse(
            "(declare-const x Int) (declare-const y Int) " +
                "(assert (and (>= x 1) (>= y 1) (= (* x x) (* 2 (* y y)))))",
        ).integerSource()
        val threads = ConcurrentHashMap.newKeySet<Thread>()
        val control = ExecutionControl(accounting = WorkMeter { threads.add(Thread.currentThread()) })
        val params = NonlinearIntegerTheoryParams(
            polynomial = PolynomialTheoryParams(cancellation = control, maximumWork = 10_000),
            maximumCandidates = 3, maximumMoves = 2,
        )
        val result = OpenTheoryPipeline.execute(source.pipelineRequest(), params, FiniteEngine.MIXED, 2).result
        assertIs<OpenTheoryResult.Unknown>(result)
        assertTrue(result.stats.portfolio.arms.all { it.failures == 0L })
        assertTrue(Thread.currentThread() in threads)
        assertTrue(threads.size <= 2)
        assertTrue(threads.all { it === Thread.currentThread() || !it.isAlive })
    }
}
