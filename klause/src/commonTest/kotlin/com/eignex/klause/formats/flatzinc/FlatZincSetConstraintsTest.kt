package com.eignex.klause.formats.flatzinc

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.propagation.bake
import com.eignex.klause.result.SolveResult
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs
import kotlin.test.assertTrue

class FlatZincSetConstraintsTest {

    @Test
    fun `a set universe should allocate one indicator per distinct value`() {
        val program = parseFlatZinc(
            """
            var set of {1, 1, 2}: s;
            solve satisfy;
            """.trimIndent(),
        )

        assertEquals(2, program.problem.numBoolVars)
        assertEquals(intArrayOf(1, 2).toList(), program.setVarsByName.getValue("s").elements.toList())
    }

    @Test
    fun `set membership should reject an integer outside the signed integer universe`() {
        val result = solveFlatZinc(
            """
            var 4294967296..4294967296: x;
            var set of {0}: s = {0};
            constraint set_in(x, s);
            solve satisfy;
            """.trimIndent(),
        )

        assertIs<SolveResult.Unsat>(result)
    }

    @Test
    fun `wide integer constants should not alias set universe elements`() {
        for (set in listOf("s", "{0}")) {
            val result = solveFlatZinc(
                """
                var set of {0}: s = {0};
                constraint set_in_reif(4294967296, $set, false);
                solve satisfy;
                """.trimIndent(),
            )

            assertIs<SolveResult.Sat>(result)
        }
    }

    @Test
    fun `reified membership should preserve values when the integer domain crosses the signed integer boundary`() {
        val result = solveFlatZinc(
            """
            var -2147483649..-2147483647: x;
            var set of {-2147483648}: s = {-2147483648};
            constraint int_eq(x, -2147483648);
            constraint set_in_reif(x, s, true);
            solve satisfy;
            """.trimIndent(),
        )

        assertIs<SolveResult.Sat>(result)
    }

    @Test
    fun `set_in with a disjoint domain should be unsat`() {
        val src = """
            var 10..20: x;
            constraint set_in(x, {1, 2, 3});
            solve satisfy;
        """.trimIndent()
        val r = solveFlatZinc(src)
        assertIs<SolveResult.Unsat>(r)
    }

    @Test
    fun `set_in_reif should channel the bool to the indicator`() {
        val src = """
            var bool: r;
            var set of 1..3: s;
            constraint set_in_reif(2, s, r);
            constraint bool_clause([r], []);
            solve satisfy;
        """.trimIndent()
        val program = parseFlatZinc(src)
        val r = program.solve()
        val sat = assertIs<SolveResult.Sat>(r)
        val rId = program.boolVarsByName.getValue("r")
        assertTrue(sat.assignment.bools[rId])
        val layout = program.setVarsByName.getValue("s")
        val twoIdx = layout.elements.indexOf(2)
        assertTrue(sat.assignment.bools[layout.indicatorBoolIds[twoIdx]])
    }

    @Test
    fun `set_card with a var target should tie cardinality to the int var`() {
        val src = """
            var set of 1..4: s;
            var 0..4: n;
            constraint set_card(s, n);
            constraint int_eq(n, 3);
            solve satisfy;
        """.trimIndent()
        val program = parseFlatZinc(src)
        val r = program.solve(randomSeed = 1L)
        val sat = assertIs<SolveResult.Sat>(r)
        val layout = program.setVarsByName.getValue("s")
        val card = layout.indicatorBoolIds.count { sat.assignment.bools[it] }
        assertEquals(3, card)
    }

    @Test
    fun `var set initializer should pin indicators to a literal or a range`() {
        val cases = listOf<Pair<String, (Int) -> Boolean>>(
            "var set of 1..5: s = {1, 3, 5};" to { e -> e in setOf(1, 3, 5) },
            "var set of 1..5: s = 2..4;" to { e -> e in 2..4 },
        )
        for ((decl, isExpected) in cases) {
            val src = "$decl\nsolve satisfy;"
            val program = parseFlatZinc(src)
            val r = program.solve()
            val sat = assertIs<SolveResult.Sat>(r)
            val layout = program.setVarsByName.getValue("s")
            for ((i, e) in layout.elements.withIndex()) {
                val expected = isExpected(e)
                assertEquals(expected, sat.assignment.bools[layout.indicatorBoolIds[i]], "element $e")
            }
        }
    }

    @Test
    fun `out of range set var array access should report a parse error`() {
        for (index in listOf(0, 2)) {
            val src = """
                array [1..1] of var set of 1..2: a;
                constraint set_card(a[$index], 1);
                solve satisfy;
            """.trimIndent()
            assertFailsWith<FlatZincParseException> { parseFlatZinc(src) }
        }
    }

    @Test
    fun `infeasible constant set constraints and initializers should compile to unsat`() {
        val cases = listOf(
            "constraint set_in(5, {1, 2}); solve satisfy;",
            "var set of 1..2: s; constraint set_in(5, s); solve satisfy;",
            "var set of 1..2: s; constraint set_partition_into([s], {3}); solve satisfy;",
            "var set of 1..2: s = {3}; solve satisfy;",
        )
        for (src in cases) {
            val program = parseFlatZinc(src)
            val result = BacktrackSolver(program.problem.bake()).solve(BacktrackParams(randomSeed = 0L))
            assertIs<SolveResult.Unsat>(result, src)
        }
    }

    @Test
    fun `set ordering should compare sorted elements when the universes differ`() {
        val cases = listOf(
            Triple("var set of {1, 3, 4}: s = {1, 4}; var set of {2, 3}: t = {2};", true, true),
            Triple("var set of {2, 3}: s = {2}; var set of {1, 3, 4}: t = {1, 4};", false, false),
            Triple("var set of {1, 3}: s = {}; var set of {2, 3}: t = {2};", true, true),
            Triple("var set of {1, 3, 4}: s = {3, 4}; var set of {2, 3}: t = {3};", false, false),
            Triple("var set of {1, 3}: s = {3}; var set of {2, 3}: t = {3};", true, false),
        )
        for ((sets, atMost, below) in cases) {
            for ((predicate, expected) in listOf("set_le_reif" to atMost, "set_lt_reif" to below)) {
                for (verdict in listOf(true, false)) {
                    val result = solveFlatZinc("$sets constraint $predicate(s, t, $verdict); solve satisfy;")
                    assertEquals(verdict == expected, result is SolveResult.Sat, "$sets $predicate $verdict")
                }
            }
        }
    }

    @Test
    fun `set membership over large intervals should stay compact and sound`() {
        val constIn = parseFlatZinc("constraint set_in(5, 1..1000000); solve satisfy;")
        assertEquals(0, constIn.problem.numFactors)
        assertIs<SolveResult.Sat>(constIn.solve())
        assertIs<SolveResult.Unsat>(solveFlatZinc("constraint set_in(0, 1..1000000); solve satisfy;"))

        val varIn = parseFlatZinc(
            """
            set of int: big = 1..1000000;
            var 0..2000000: x;
            constraint set_in(x, big);
            solve satisfy;
            """.trimIndent(),
        )
        assertTrue(varIn.problem.numFactors <= 2, "factors=${varIn.problem.numFactors}")
        val sat = assertIs<SolveResult.Sat>(varIn.solve())
        assertTrue(sat.assignment.intValue(varIn.intVarsByName.getValue("x")) in 1L..1000000L)
        assertIs<SolveResult.Unsat>(
            solveFlatZinc(
                "var 0..2000000: x; constraint set_in(x, 1..1000000); constraint int_eq(x, 0); solve satisfy;",
            ),
        )

        val reifIn = parseFlatZinc(
            """
            var 0..2000000: x;
            var bool: r;
            constraint set_in_reif(x, 1..1000000, r);
            constraint int_eq(x, 5);
            solve satisfy;
            """.trimIndent(),
        )
        assertTrue(reifIn.problem.numFactors <= 10, "factors=${reifIn.problem.numFactors}")
        val reifSat = assertIs<SolveResult.Sat>(reifIn.solve())
        assertTrue(reifSat.assignment.boolValue(reifIn.boolVarsByName.getValue("r")))

        val reifOut = parseFlatZinc(
            """
            var 0..2000000: x;
            var bool: r;
            constraint set_in_reif(x, 1..1000000, r);
            constraint int_eq(x, 0);
            solve satisfy;
            """.trimIndent(),
        )
        val reifOutSat = assertIs<SolveResult.Sat>(reifOut.solve())
        assertEquals(false, reifOutSat.assignment.boolValue(reifOut.boolVarsByName.getValue("r")))

        val multiCases = listOf(
            "var 0..20: x; constraint set_in(x, {1, 2, 3, 10}); constraint int_eq(x, 2); solve satisfy;" to true,
            "var 0..20: x; constraint set_in(x, {1, 2, 3, 10}); constraint int_eq(x, 5); solve satisfy;" to false,
            "var 0..20: x; constraint set_in_reif(x, {1, 2, 3, 10}, true); constraint int_eq(x, 10); solve satisfy;" to
                true,
            "var 0..20: x; constraint set_in_reif(x, {1, 2, 3, 10}, false); constraint int_eq(x, 5); solve satisfy;" to
                true,
            "var 0..20: x; constraint set_in_reif(x, {1, 2, 3, 10}, false); constraint int_eq(x, 2); solve satisfy;" to
                false,
        )
        for ((source, expectedSat) in multiCases) {
            assertEquals(expectedSat, solveFlatZinc(source) is SolveResult.Sat, source)
        }
    }

    @Test
    fun `named constant set arrays should resolve in variable set array constraints`() {
        val satCases = listOf(
            "array[1..2] of set of int: a = [{1}, {2}]; constraint array_var_set_element(1, a, {1}); solve satisfy;",
            "array[1..2] of set of int: a = [{1}, {2}]; constraint all_disjoint(a); solve satisfy;",
            "array[1..2] of set of int: a = [{1}, {2}]; constraint set_partition_into(a, {1, 2}); solve satisfy;",
            "array[1..2] of set of int: a = [{1}, {2}]; var set of 1..2: s; constraint set_eq(s, a[1]); solve satisfy;",
        )
        for (source in satCases) {
            assertIs<SolveResult.Sat>(solveFlatZinc(source), source)
        }

        val unsatCases = listOf(
            "array[1..2] of set of int: a = [{1}, {2}]; constraint array_var_set_element(2, a, {1}); solve satisfy;",
            "array[1..2] of set of int: a = [{1, 2}, {2, 3}]; constraint all_disjoint(a); solve satisfy;",
        )
        for (source in unsatCases) {
            assertIs<SolveResult.Unsat>(solveFlatZinc(source), source)
        }
    }
}
