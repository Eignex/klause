package com.eignex.klause.formats.flatzinc

import com.eignex.klause.result.SolveResult
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs

class FlatZincSetOpsDifferenceTest {
    @Test
    fun `set difference should reject uncancelled members outside the result universe`() {
        val cases = listOf("set_diff" to "{1}", "fzn_set_diff" to "1..2")
        for ((predicate, rightUniverse) in cases) {
            val result = solveFlatZinc(
                """
                var set of {2}: left = {2};
                var set of $rightUniverse: right = {1};
                var set of {1}: result;
                constraint $predicate(left, right, result);
                solve satisfy;
                """.trimIndent(),
            )

            assertIs<SolveResult.Unsat>(result, predicate)
        }
    }

    @Test
    fun `set difference should allow an excluded member cancelled by the right input`() {
        val program = parseFlatZinc(
            """
            var set of {1}: result :: output_var;
            constraint set_diff({1, 2}, {2, 3}, result);
            solve satisfy;
            """.trimIndent(),
        )

        val result = program.solve()

        val sat = assertIs<SolveResult.Sat>(result)
        assertEquals("result = {1};", writeFlatZincSolution(program, sat.assignment).lineSequence().first())
    }
}
