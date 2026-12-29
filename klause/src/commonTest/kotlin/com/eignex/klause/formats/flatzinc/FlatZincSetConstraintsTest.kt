package com.eignex.klause.formats.flatzinc

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Cardinality
import com.eignex.klause.factor.table.Element
import com.eignex.klause.propagation.bake
import com.eignex.klause.result.SolveResult
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs
import kotlin.test.assertTrue

class FlatZincSetConstraintsTest {

    @Test
    fun `covered set lookups share their indicator channels`() {
        val program = parseFlatZinc(
            """
            var set of 1..4: s; var 1..4: x; var 1..4: y; var bool: r;
            constraint set_in(x,s) :: klause_redundant;
            constraint set_in_reif(y,s,r);
            solve satisfy;
            """.trimIndent(),
        )

        val problem = program.problem
        val lookups = problem.factors.filterIsInstance<Element>()
        val implied = checkNotNull(problem.impliedFactorMask)

        assertTrue(lookups.first() !== lookups.last())
        assertEquals(lookups.first().arr.toList(), lookups.last().arr.toList())
        assertTrue(problem.factors.indices.none { problem.factors[it] is Linear && implied[it] })
    }

    @Test
    fun `a reified sparse lookup permits false outside the set universe`() {
        val program = parseFlatZinc(
            """
            var set of {1,3}: s = {1,3}; var 0..3: x; var bool: r;
            constraint set_in_reif(x,s,r);
            solve satisfy;
            """.trimIndent(),
        )

        val pairs = BacktrackSolver(program.problem.bake()).enumerate(BacktrackParams(randomSeed = 0L))
            .map { it.ints[program.intVarsByName.getValue("x")] to it.bools[program.boolVarsByName.getValue("r")] }
            .toSet()

        assertEquals(setOf(0L to false, 1L to true, 2L to false, 3L to true), pairs)
    }

    @Test
    fun `a sparse asserted lookup uses only reachable indicators`() {
        val program = parseFlatZinc(
            "var set of {1,3,7}: s; var 0..4: x; constraint set_in(x,s); solve satisfy;",
        )

        val values = BacktrackSolver(program.problem.bake()).enumerate(BacktrackParams(randomSeed = 0L))
            .map { it.ints[program.intVarsByName.getValue("x")] }.toSet()

        assertEquals(setOf(1L, 3L), values)
        assertEquals(values.size, program.problem.factors.filterIsInstance<Element>().single().size)
    }

    @Test
    fun `a variable union counts repeated part indicators with multiplicity`() {
        val program = parseFlatZinc(
            """
            var set of {1}: a; var set of {1,2}: u;
            constraint set_partition_into([a,a],u);
            solve satisfy;
            """.trimIndent(),
        )

        val solution = BacktrackSolver(program.problem.bake()).enumerate(BacktrackParams(randomSeed = 0L)).single()

        assertTrue(program.setVarsByName.getValue("u").indicatorBoolIds.none(solution::boolValue))
        assertTrue(program.problem.factors.filterIsInstance<Cardinality>().any { it.min == 1 && it.max == 1 })
    }

    @Test
    fun `an uncovered constant partition range is infeasible without expansion`() {
        val result = solveFlatZinc(
            "var set of {1}: s; constraint set_partition_into([s],-2147483648..2147483647); solve satisfy;",
        )

        assertIs<SolveResult.Unsat>(result)
    }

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
            Triple("var set of {-2147483648,1}: s = {}; var set of {-2147483648,1}: t = {1};", true, true),
            Triple(
                "var set of {-2147483648,1}: s = {-2147483648,1}; var set of {-2147483648}: t = {-2147483648};",
                false, false,
            ),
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
    fun `set membership should evaluate constants against large intervals`() {
        val cases = listOf(
            "constraint set_in(5, 1..1000000000); solve satisfy;" to true,
            "constraint set_in(0, 1..1000000000); solve satisfy;" to false,
            "constraint set_in_reif(5, 1..1000000000, true); solve satisfy;" to true,
            "constraint set_in_reif(0, 1..1000000000, false); solve satisfy;" to true,
            "constraint set_in(0, {4294967296}); solve satisfy;" to false,
            "constraint set_in(4294967296, {4294967296}); solve satisfy;" to true,
        )
        for ((source, expectedSat) in cases) {
            assertEquals(expectedSat, solveFlatZinc(source) is SolveResult.Sat, source)
        }
    }

    @Test
    fun `set membership should constrain variables over large intervals and named set parameters`() {
        val program = parseFlatZinc(
            """
            set of int: big = 1..1000000000;
            var 0..2000000000: x;
            constraint set_in(x, big);
            solve satisfy;
            """.trimIndent(),
        )

        val sat = assertIs<SolveResult.Sat>(program.solve())

        assertTrue(sat.assignment.intValue(program.intVarsByName.getValue("x")) in 1L..1000000000L)
    }

    @Test
    fun `set membership should reject variable values outside a large interval`() {
        val result = solveFlatZinc(
            "var 0..2000000000: x; constraint set_in(x, 1..1000000000); constraint int_eq(x, 0); solve satisfy;",
        )

        assertIs<SolveResult.Unsat>(result)
    }

    @Test
    fun `reified set membership should track variables against large intervals`() {
        for ((value, expected) in listOf(5 to true, 0 to false)) {
            val program = parseFlatZinc(
                """
                var 0..2000000000: x;
                var bool: r;
                constraint set_in_reif(x, 1..1000000000, r);
                constraint int_eq(x, $value);
                solve satisfy;
                """.trimIndent(),
            )

            val sat = assertIs<SolveResult.Sat>(program.solve())

            assertEquals(expected, sat.assignment.boolValue(program.boolVarsByName.getValue("r")), "x=$value")
        }
    }

    @Test
    fun `set membership should enforce multi interval sets for plain and reified constraints`() {
        val cases = listOf(
            "var 0..20: x; constraint set_in(x, {1, 2, 3, 10}); constraint int_eq(x, 2); solve satisfy;" to true,
            "var 0..20: x; constraint set_in(x, {1, 2, 3, 10}); constraint int_eq(x, 5); solve satisfy;" to false,
            "var 0..20: x; constraint set_in_reif(x, {1, 2, 3, 10}, true); constraint int_eq(x, 10); solve satisfy;" to
                true,
            "var 0..20: x; constraint set_in_reif(x, {1, 2, 3, 10}, false); constraint int_eq(x, 5); solve satisfy;" to
                true,
            "var 0..20: x; constraint set_in_reif(x, {1, 2, 3, 10}, false); constraint int_eq(x, 2); solve satisfy;" to
                false,
        )
        for ((source, expectedSat) in cases) {
            assertEquals(expectedSat, solveFlatZinc(source) is SolveResult.Sat, source)
        }
    }

    @Test
    fun `named constant set arrays should satisfy matching variable set array constraints`() {
        val satCases = listOf(
            "array[1..2] of set of int: a = [{1}, {2}]; constraint array_var_set_element(1, a, {1}); solve satisfy;",
            "array[1..2] of set of int: a = [{1}, {2}]; constraint all_disjoint(a); solve satisfy;",
            "array[1..2] of set of int: a = [{1}, {2}]; constraint set_partition_into(a, {1, 2}); solve satisfy;",
            "array[1..2] of set of int: a = [{1}, {2}]; var set of 1..2: s; constraint set_eq(s, a[1]); solve satisfy;",
        )
        for (source in satCases) {
            assertIs<SolveResult.Sat>(solveFlatZinc(source), source)
        }
    }

    @Test
    fun `named constant set arrays should reject violated variable set array constraints`() {
        val unsatCases = listOf(
            "array[1..2] of set of int: a = [{1}, {2}]; constraint array_var_set_element(2, a, {1}); solve satisfy;",
            "array[1..2] of set of int: a = [{1, 2}, {2, 3}]; constraint all_disjoint(a); solve satisfy;",
        )
        for (source in unsatCases) {
            assertIs<SolveResult.Unsat>(solveFlatZinc(source), source)
        }
    }
}
