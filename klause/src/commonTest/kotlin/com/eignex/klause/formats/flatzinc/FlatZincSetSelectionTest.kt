package com.eignex.klause.formats.flatzinc

import com.eignex.klause.factor.table.Element
import com.eignex.klause.result.SolveResult
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertTrue

class FlatZincSetSelectionTest {
    @Test
    fun `a constant row too large for the result is excluded without expanding its range`() {
        for (operation in listOf("array_set_element", "array_var_set_element")) {
            val program = parseFlatZinc(
                """
                array [1..2] of set of int: rows = [-2147483648..2147483647,{2}];
                var 0..3: i; var set of 1..2: r;
                constraint $operation(i,rows,r);
                solve satisfy;
                """.trimIndent(),
            )

            val sample = assertIs<SolveResult.Sat>(program.solve()).assignment

            assertEquals(2L, sample.ints[program.intVarsByName.getValue("i")])
            val ids = program.setVarsByName.getValue("r").indicatorBoolIds
            assertEquals(listOf(false, true), ids.map(sample::boolValue))
        }
    }

    @Test
    fun `variable rows constrain outside members only while selected`() {
        val result = solveFlatZinc(
            """
            var set of {1}: a; var set of {2}: b = {2}; var set of {1}: r = {1};
            constraint array_var_set_element(1,[a,b],r);
            solve satisfy;
            """.trimIndent(),
        )

        assertIs<SolveResult.Sat>(result)
    }

    @Test
    fun `singleton rows share index tests and omit absent entries`() {
        val program = parseFlatZinc(
            """
            var 1..4: i; var set of 1..4: r;
            constraint array_set_element(i,[{1},{2},{3},{4}],r);
            solve satisfy;
            """.trimIndent(),
        )

        val elements = program.problem.factors.filterIsInstance<Element>()

        assertTrue(elements.none { it.size == program.setVarsByName.getValue("r").elements.size })
    }

    @Test
    fun `constant ranges stop at their endpoints and skip incompatible rows`() {
        val program = parseFlatZinc(
            """
            var 1..3: i; var set of {1,2,4,5}: r;
            constraint array_set_element(i,[1..5,1..2,4..5],r);
            constraint set_in(4,r);
            solve satisfy;
            """.trimIndent(),
        )

        val sample = assertIs<SolveResult.Sat>(program.solve()).assignment

        assertEquals(3L, sample.intValue(program.intVarsByName.getValue("i")))
        val ids = program.setVarsByName.getValue("r").indicatorBoolIds
        assertEquals(listOf(false, false, true, true), ids.map(sample::boolValue))
    }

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
}
