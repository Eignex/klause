package com.eignex.klause.formats.flatzinc

import com.eignex.klause.factor.table.Element
import com.eignex.klause.result.SolveResult
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertTrue

class FlatZincSetSelectionTest {
    @Test
    fun `variable set selection should use the source one based index`() {
        val program =
            parseFlatZinc(
                """
            var 3..3: i;
            var set of 1..3: a = {1};
            var set of 1..3: b = {2};
            var set of 1..3: c = {3};
            var set of 1..3: r;
            constraint array_var_set_element(i, [a,b,c], r);
            solve satisfy;
                """.trimIndent(),
            )

        val sample = assertIs<SolveResult.Sat>(program.solve()).assignment

        val result = program.setVarsByName.getValue("r")
        assertEquals(listOf(false, false, true), result.indicatorBoolIds.map(sample::boolValue))
        assertEquals(3, program.problem.factors.filterIsInstance<Element>().size)
    }

    @Test
    fun `set selection should forbid a selected member outside the result universe`() {
        for (operation in listOf("array_set_element", "array_var_set_element")) {
            val arrays = if (operation == "array_set_element") {
                "array[1..2] of set of int: choices = [{1}, {2}];"
            } else {
                "var set of 1..2: a = {1}; var set of 1..2: b = {2}; " +
                    "array[1..2] of var set of 1..2: choices = [a,b];"
            }
            val result = solveFlatZinc(
                """
                $arrays
                var 2..2: i;
                var set of {1}: r;
                constraint $operation(i, choices, r);
                solve satisfy;
                """.trimIndent(),
            )

            assertIs<SolveResult.Unsat>(result)
        }
    }

    @Test
    fun `empty set universes should enforce the index range`() {
        val program =
            parseFlatZinc(
                """
            array[1..2] of set of int: choices = [{}, {}];
            var 0..0: i;
            var set of {}: r;
            constraint array_set_element(i, choices, r);
            solve satisfy;
                """.trimIndent(),
            )

        val result = program.solve()

        assertEquals(1, program.problem.factors.filterIsInstance<Element>().size)
        assertIs<SolveResult.Unsat>(result)
    }

    @Test
    fun `empty set selection arrays should be unsatisfiable`() {
        for (operation in listOf("array_set_element", "array_var_set_element")) {
            val result = solveFlatZinc(
                """
                var 1..1: i;
                var set of 1..2: r;
                constraint $operation(i, [], r);
                solve satisfy;
                """.trimIndent(),
            )

            assertIs<SolveResult.Unsat>(result)
        }
    }

    @Test
    fun `sparse variable set selection should reuse a single absent column`() {
        val count = 100
        val rows = (1..count).joinToString(", ") { "{$it}" }
        val program = parseFlatZinc(
            """
            var 42..42: i;
            var set of 1..$count: r;
            constraint array_var_set_element(i, [$rows], r);
            solve satisfy;
            """.trimIndent(),
        )

        assertTrue(program.problem.numIntVars <= 2 * count + 5, "intVars=${program.problem.numIntVars}")
        val sample = assertIs<SolveResult.Sat>(program.solve()).assignment
        val result = program.setVarsByName.getValue("r")
        val selected = result.elements.filterIndexed { idx, _ -> sample.boolValue(result.indicatorBoolIds[idx]) }
        assertEquals(listOf(42), selected)
    }
}
