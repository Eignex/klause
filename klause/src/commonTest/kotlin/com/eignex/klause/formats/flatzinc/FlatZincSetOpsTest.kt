package com.eignex.klause.formats.flatzinc

import com.eignex.klause.result.SolveResult
import kotlin.test.Test
import kotlin.test.assertIs
import kotlin.test.assertTrue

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
    fun `all disjoint should find pairwise disjoint sets across many variables`() {
        val program = parseFlatZinc(
            """
            array[1..200] of var set of 1..10: sets;
            constraint set_in(1, sets[1]);
            constraint all_disjoint(sets);
            solve satisfy;
            """.trimIndent(),
        )

        val sat = assertIs<SolveResult.Sat>(program.solve())
        val layouts = (program.arraysByName.getValue("sets") as FlatZincArray.SetVars).layouts
        for (value in 1..10) {
            val holders = layouts.count { layout ->
                val idx = layout.elements.indexOf(value)
                idx >= 0 && sat.assignment.boolValue(layout.indicatorBoolIds[idx])
            }
            assertTrue(holders <= 1, "value $value appeared in $holders sets")
        }
    }

    @Test
    fun `all disjoint should reject overlapping or repeated non empty sets`() {
        val cases = listOf(
            """
            var set of 1..3: a = {1, 2};
            var set of 1..3: b = {2, 3};
            constraint all_disjoint([a, b]);
            solve satisfy;
            """.trimIndent(),
            """
            var set of 1..2: a = {1};
            constraint all_disjoint([a, a]);
            solve satisfy;
            """.trimIndent(),
        )
        for (source in cases) {
            assertIs<SolveResult.Unsat>(solveFlatZinc(source), source)
        }
    }
}
