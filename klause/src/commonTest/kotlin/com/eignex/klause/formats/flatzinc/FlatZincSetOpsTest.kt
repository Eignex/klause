package com.eignex.klause.formats.flatzinc

import com.eignex.klause.factor.bool.Cardinality
import com.eignex.klause.result.SolveResult
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs

class FlatZincSetOpsTest {
    @Test
    fun `set intersection should forbid shared members outside the result universe`() {
        val results = listOf("" to "1..0", "var set of {1}: result;" to "result")
        for ((declaration, output) in results) {
            val result = solveFlatZinc(
                """
                var set of 1..2: a = {2};
                var set of 2..3: b = {2};
                $declaration
                constraint set_intersect(a, b, $output);
                solve satisfy;
                """.trimIndent(),
            )

            assertIs<SolveResult.Unsat>(result, "result $output")
        }
    }

    @Test
    fun `all disjoint should emit one cardinality per shared element and forbid overlaps`() {
        val program = parseFlatZinc(
            """
            array[1..200] of var set of 1..10: sets;
            constraint all_disjoint(sets);
            solve satisfy;
            """.trimIndent(),
        )

        assertEquals(10, program.problem.numFactors)
        assertEquals(10, program.problem.factors.filterIsInstance<Cardinality>().size)
        assertIs<SolveResult.Sat>(program.solve())

        val overlap = solveFlatZinc(
            """
            var set of 1..3: a = {1, 2};
            var set of 1..3: b = {2, 3};
            constraint all_disjoint([a, b]);
            solve satisfy;
            """.trimIndent(),
        )
        assertIs<SolveResult.Unsat>(overlap)

        val repeated = solveFlatZinc(
            """
            var set of 1..2: a = {1};
            constraint all_disjoint([a, a]);
            solve satisfy;
            """.trimIndent(),
        )
        assertIs<SolveResult.Unsat>(repeated)
    }
}
