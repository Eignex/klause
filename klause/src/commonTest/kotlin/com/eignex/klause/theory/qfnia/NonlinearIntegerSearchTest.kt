package com.eignex.klause.theory.qfnia

import com.eignex.klause.theory.qfnra.QfNraReason
import com.eignex.klause.theory.qfnra.QfNraResult
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull

class NonlinearIntegerSearchTest {
    @Test
    fun `search should discover exact integer witnesses outside machine words`() {
        val problem = integerProblem(
            "(declare-const x Int) (assert (= x 100000000000000000000)) " +
                "(assert (= (* x x) 10000000000000000000000000000000000000000))",
        )

        val execution = solveNonlinearIntegers(
            problem,
            NonlinearIntegerParams(
                strategy = NonlinearIntegerStrategy.SEARCH,
            ),
        )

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
    fun `heuristic strategies should search checked integer candidates`() {
        val problem = integerProblem("(declare-const x Int) (assert (= (* x x) 4))")

        for (strategy in listOf(NonlinearIntegerStrategy.LOCAL_SEARCH, NonlinearIntegerStrategy.ALNS)) {
            val params = NonlinearIntegerParams(strategy = strategy, maximumCandidates = 4)

            val unmoved = solveNonlinearIntegers(problem, params.copy(maximumCandidates = 1))
            val moved = solveNonlinearIntegers(problem, params)

            assertIs<QfNraResult.Unknown>(unmoved.result)
            val value = assertNotNull(assertIs<QfNraResult.Satisfiable>(moved.result).assignment.realValue(0).rational)
            assertEquals(BigFraction.ofLong(4), value * value)
        }
    }

    @Test
    fun `mixed source completion should preserve exact irrational real witnesses`() {
        val problem = integerProblem(
            "(declare-const n Int) (declare-const x Real) (assert (= n 2)) (assert (= (* x x) (to_real n)))",
        )

        val execution = solveNonlinearIntegers(
            problem,
            NonlinearIntegerParams(
                strategy = NonlinearIntegerStrategy.SEARCH,
            ),
        )

        val witness = assertIs<QfNraResult.Satisfiable>(execution.result).assignment
        assertEquals("2", witness.realValue(0).rational.toString())
        assertEquals(null, witness.realValue(1).rational)
    }

    @Test
    fun `certified real refutation should terminate search and heuristic strategies`() {
        val problem = integerProblem("(declare-const x Int) (assert (= (* x x) (- 1)))")

        val search = solveNonlinearIntegers(problem, NonlinearIntegerParams(strategy = NonlinearIntegerStrategy.SEARCH))
        val heuristic = solveNonlinearIntegers(
            problem,
            NonlinearIntegerParams(
                strategy = NonlinearIntegerStrategy.LOCAL_SEARCH,
                maximumCandidates = 2,
            ),
        )

        assertIs<QfNraResult.Unsatisfiable>(search.result)
        assertIs<QfNraResult.Unsatisfiable>(heuristic.result)
    }
}
