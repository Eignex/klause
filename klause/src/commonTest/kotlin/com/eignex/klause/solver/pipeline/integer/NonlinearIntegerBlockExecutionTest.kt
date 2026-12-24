package com.eignex.klause.solver.pipeline.integer

import com.eignex.klause.backtrack.NodeBudget
import com.eignex.klause.solver.open.NonlinearIntegerTheoryParams
import com.eignex.klause.solver.open.OpenTheoryResult
import com.eignex.klause.solver.pipeline.polynomial.executeSmt
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs

class NonlinearIntegerBlockExecutionTest {
    @Test
    fun `independent nonlinear integer components should refute a contradictory component under a tight cap`() {
        val nonlinear = (0 until 5).joinToString("\n") { i ->
            "(declare-const x$i Int) (declare-const y$i Int) " +
                "(assert (= (* x$i y$i) 6)) (assert (>= x$i 2)) (assert (>= y$i 2))"
        }
        val script = """
            $nonlinear
            (declare-const a Int)
            (declare-const b Int)
            (assert (= (+ (* 2 a) (* 2 b)) 1))
            (check-sat)
        """.trimIndent()

        val (execution, _) = executeSmt(
            script,
            nonlinearInteger = NonlinearIntegerTheoryParams(
                maximumCandidates = 1L,
                nodeBudget = NodeBudget(10L),
            ),
            boundCancellation = ExecutionControl { true },
        )

        assertIs<OpenTheoryResult.Unsat>(execution.result.result)
    }

    @Test
    fun `independent nonlinear integer components should join integer witnesses across components`() {
        val script = """
            (declare-const x Int)
            (declare-const u Int)
            (declare-const w Int)
            (assert (= (* x x) 4))
            (assert (> x 0))
            (assert (= (* u u) 9))
            (assert (< u 0))
            (assert (>= w 7))
            (assert (<= w 7))
            (check-sat)
        """.trimIndent()

        val (execution, intNames) = executeSmt(script)

        val assignment = assertIs<OpenTheoryResult.Sat>(execution.result.result).assignment
        assertEquals(2L, assignment.intValue(intNames.getValue("x")).toLong())
        assertEquals(-3L, assignment.intValue(intNames.getValue("u")).toLong())
        assertEquals(7L, assignment.intValue(intNames.getValue("w")).toLong())
    }

    @Test
    fun `finite candidate limits should stay bounded across nonlinear integer components`() {
        val blocks = (0 until 5).joinToString("\n") { i ->
            "(declare-const x$i Int) (declare-const y$i Int) " +
                "(assert (= (* x$i y$i) 6)) (assert (>= x$i 2)) (assert (>= y$i 2))"
        }
        val script = """
            $blocks
            (check-sat)
        """.trimIndent()

        val (execution, _) = executeSmt(
            script,
            nonlinearInteger = NonlinearIntegerTheoryParams(maximumCandidates = 1L),
        )

        assertIs<OpenTheoryResult.Unknown>(execution.result.result)
    }
}
