package com.eignex.klause.theory.qfnia

import com.eignex.klause.theory.qfnra.QfNraReason
import com.eignex.klause.theory.qfnra.QfNraResult
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs

class NonlinearIntegerSearchTest {
    @Test
    fun `search should discover exact integer witnesses outside machine words`() {
        val problem = integerProblem(
            "(declare-const x Int) (assert (= x 100000000000000000000)) " +
                "(assert (= (* x x) 10000000000000000000000000000000000000000))",
        )

        val execution = solveNonlinearIntegers(problem, NonlinearIntegerParams())

        val witness = assertIs<QfNraResult.Satisfiable>(execution.result).assignment
        assertEquals("100000000000000000000", witness.realValue(0).rational.toString())
    }

    @Test
    fun `unsatisfiable integer candidate exhaustion should never refute an open source`() {
        val problem = integerProblem("(declare-const x Int) (assert (= (* x x x) 2))")

        val execution = solveNonlinearIntegers(problem, NonlinearIntegerParams(maximumCandidates = 2))

        assertEquals(QfNraReason.WorkLimit, assertIs<QfNraResult.Unknown>(execution.result).reason)
    }

    @Test
    fun `mixed source completion should preserve exact irrational real witnesses`() {
        val problem = integerProblem(
            "(declare-const n Int) (declare-const x Real) (assert (= n 2)) (assert (= (* x x) (to_real n)))",
        )

        val execution = solveNonlinearIntegers(problem, NonlinearIntegerParams())

        val witness = assertIs<QfNraResult.Satisfiable>(execution.result).assignment
        assertEquals("2", witness.realValue(0).rational.toString())
        assertEquals(null, witness.realValue(1).rational)
    }

    @Test
    fun `certified real refutation should terminate search`() {
        val problem = integerProblem("(declare-const x Int) (assert (= (* x x) (- 1)))")

        val search = solveNonlinearIntegers(problem, NonlinearIntegerParams())

        assertIs<QfNraResult.Unsatisfiable>(search.result)
    }
}
