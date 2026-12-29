package com.eignex.klause.solver.pipeline.finite

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.bake
import com.eignex.klause.solver.source.SourceCompletion
import com.eignex.klause.solver.source.SourcePoint
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.bigIntOf
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs

class FinitePointCompletionTest {
    @Test
    fun `columns the point does not hold should be decided around it`() {
        val completion = sumOfNine().completion()

        val completed = assertIs<SourceCompletion.Completed>(
            completion.complete(intPoint(0 to 4), ExecutionControl.Never),
        )

        assertEquals(listOf(4L, 5L), completed.sample.ints.toList())
    }

    @Test
    fun `a column the problem settled should keep the value of the problem`() {
        val completion = sumOfNine(first = IntDomain(1, 1)).completion()

        val completed = assertIs<SourceCompletion.Completed>(
            completion.complete(intPoint(0 to 3, 1 to 8), ExecutionControl.Never),
        )

        assertEquals(listOf(1L, 8L), completed.sample.ints.toList())
    }

    @Test
    fun `a point the problem refutes should be withheld`() {
        // Either value of the second variable forces the first.
        val problem = Problem.of(2, 0, emptyArray(), arrayOf(Clause(intArrayOf(0, 2)), Clause(intArrayOf(0, 3))))
        val point = SourcePoint(mapOf(0 to false), emptyMap(), emptyMap())

        val completion = problem.completion()

        assertIs<SourceCompletion.Withheld>(completion.complete(point, ExecutionControl.Never))
    }

    @Test
    fun `a point without a column should be withheld`() {
        val completion = sumOfNine().completion()

        assertIs<SourceCompletion.Withheld>(completion.complete(intPoint(), ExecutionControl.Never))
    }

    @Test
    fun `a stopped completion should finish when it is asked again`() {
        val completion = sumOfNine().completion()
        val point = intPoint(0 to 4)

        assertIs<SourceCompletion.Stopped>(completion.complete(point, ExecutionControl { true }))
        assertIs<SourceCompletion.Completed>(completion.complete(point, ExecutionControl.Never))
    }

    private fun sumOfNine(first: IntDomain = IntDomain(0, 9)) = Problem.of(
        0, 2, arrayOf(first, IntDomain(0, 9)),
        arrayOf(Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.EQ, 9)),
    )

    private fun intPoint(vararg values: Pair<Int, Int>) =
        SourcePoint(emptyMap(), values.associate { (column, value) -> column to bigIntOf(value) }, emptyMap())

    private fun Problem.completion() =
        finitePointCompletion(BacktrackSolver(bake()), BacktrackParams(randomSeed = 0L))
}
