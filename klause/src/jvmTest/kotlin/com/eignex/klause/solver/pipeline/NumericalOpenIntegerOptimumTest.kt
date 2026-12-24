package com.eignex.klause.solver.pipeline

import com.eignex.klause.RuntimeInitializedTest
import com.eignex.klause.solver.execution.SourceExecutionResult
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.open.OpenTheoryExecution
import com.eignex.klause.solver.open.OpenTheoryOptimum
import com.eignex.klause.solver.source.SourceSetup
import org.junit.runner.RunWith
import org.junit.runners.Parameterized
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs

@RunWith(Parameterized::class)
class NumericalOpenIntegerOptimumTest(
    @Suppress("unused") private val name: String,
    private val text: String,
    private val objective: Int,
    private val maximize: Boolean,
    private val expected: Long,
) : RuntimeInitializedTest() {
    @Test
    fun `numerical FlatZinc should prove the optimum over open integer factors`() {
        val request = openIntegerProductRequest(
            null, text, objective = LinearObjective(intCoefficients = LongArray(3) { if (it == objective) 1 else 0 }),
            maximize = maximize,
        )

        val execution = assertIs<SourceExecutionResult.Linear>(SourceSetup.execute(request))
        val optimum = assertIs<OpenTheoryOptimum.Optimal>(
            assertIs<OpenTheoryExecution.Optimize>(execution.result).result)

        assertEquals(expected.toString(), optimum.assignment.intValue(objective))
    }

    companion object {
        private val ROUNDED_OBJECTIVE = """
            var int: x;
            var int: y;
            var int: o;
            constraint int_times(x, y, 6);
            constraint int_lin_eq([1000000000001, 1000000000000, -1], [x, y, o], 0);
            constraint int_lin_le([-1], [x], -1);
            solve satisfy;
        """.trimIndent()

        private val DOMAIN_HOLE = """
            var int: x;
            var int: y;
            var {1, 2, 5, 9}: a;
            constraint int_times(x, y, 12);
            constraint int_lin_eq([1, -1], [x, a], 0);
            solve satisfy;
        """.trimIndent()

        @JvmStatic
        @Parameterized.Parameters(name = "{0}")
        fun parameters(): List<Array<Any>> = listOf(
            arrayOf("minimize", SUMMED_FACTORS, 2, false, -7L),
            arrayOf("maximize", SUMMED_FACTORS, 2, true, 7L),
            arrayOf("rounded objective", ROUNDED_OBJECTIVE, 2, false, 5000000000002L),
            arrayOf("domain hole", DOMAIN_HOLE, 1, false, 6L),
        )
    }
}
