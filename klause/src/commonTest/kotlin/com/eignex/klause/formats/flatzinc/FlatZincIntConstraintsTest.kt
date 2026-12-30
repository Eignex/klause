package com.eignex.klause.formats.flatzinc

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.factor.arithmetic.ArrayMinMax
import com.eignex.klause.factor.arithmetic.DivMod
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.global.AllDifferent
import com.eignex.klause.factor.table.Element
import com.eignex.klause.localsearch.LocalSearchModel
import com.eignex.klause.presolve.PresolveConfig
import com.eignex.klause.presolve.Presolver
import com.eignex.klause.propagation.bake
import com.eignex.klause.result.SolveResult
import com.eignex.klause.solution.Assumptions
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs
import kotlin.test.assertNotNull

class FlatZincIntConstraintsTest {
    private val recovery = PresolveConfig.parse("integer-structure")

    @Test
    fun `a shared division is implied only when all its uses are classified`() {
        val declarations = "var 0..8: a; var 1..3: b; var 0..8: q; var 0..2: r;"
        val div = "constraint int_div(a,b,q)"
        val mod = "constraint int_mod(a,b,r)"
        for ((first, second, implied) in listOf(
            Triple("$div :: klause_redundant", mod, false),
            Triple(mod, "$div :: klause_redundant", false),
            Triple("$mod :: klause_symmetry", div, false),
            Triple(div, "$mod :: klause_symmetry", false),
            Triple("$div :: klause_symmetry", "$mod :: klause_redundant", true),
        )) {
            val problem = parseFlatZinc("$declarations $first; $second; solve satisfy;").problem

            val index = problem.factors.indices.single { problem.factors[it] is DivMod }

            assertEquals(implied, problem.impliedFactorMask?.get(index) == true, first)
        }
    }

    @Test
    fun `ordinary division promotes only its own relation when quotient outputs coincide`() {
        val problem = parseFlatZinc(
            """
            var 0..8: a; var 0..8: b; var 0..4: q; var 0..1: r;
            constraint int_div(a,2,q) :: klause_redundant;
            constraint int_div(b,2,q) :: klause_redundant;
            constraint int_mod(a,2,r);
            solve satisfy;
            """.trimIndent(),
        ).problem

        val relations = problem.factors.indices.filter { problem.factors[it] is DivMod }

        assertEquals(listOf(false, true), relations.map { problem.impliedFactorMask?.get(it) == true })
    }

    @Test
    fun `equal pipe lengths should retain independent scaled cost slack`() {
        val result = solveFlatZinc(
            """
            var 12811..12811: length_a;
            var 12811..12811: length_b;
            var 0..1000000000: scaled_a;
            var 0..1000000000: scaled_b;
            var 910..910: cost_a;
            var 1050..1050: cost_b;
            constraint int_lin_le([1,-1000], [length_a,scaled_a], 0);
            constraint int_lin_eq([1,-70], [cost_a,scaled_a], 0);
            constraint int_lin_le([1,-1000], [length_b,scaled_b], 0);
            constraint int_lin_eq([1,-70], [cost_b,scaled_b], 0);
            solve satisfy;
            """.trimIndent(),
        )

        assertIs<SolveResult.Sat>(result)
    }

    @Test
    fun `wide all different predicates should retain their global relation`() {
        for (predicate in listOf("all_different_int", "alldifferent_except_0")) {
            val program = parseFlatZinc(
                """
                var 0..3000000000: x;
                var 0..3000000000: y;
                var 0..3000000000: z;
                constraint $predicate([x, y, z]);
                solve satisfy;
                """.trimIndent(),
            )

            val relation = assertIs<AllDifferent>(program.problem.factors.single())
            assertEquals(3, relation.vars.size)
            assertEquals(if (predicate == "all_different_int") emptyList() else listOf(0L), relation.exceptSet.toList())
        }
    }

    @Test
    fun `negative bounds should make nonnegative channel sums false without restricting their inputs`() {
        for (op in listOf("le", "eq")) {
            for (bound in listOf(-1L, Long.MIN_VALUE)) {
                val assignments = channelledAssignments(
                    "constraint int_lin_${op}_reif([${Long.MAX_VALUE}, 2, 0], [x, x, y], $bound, r);",
                )

                assertEquals(
                    setOf(
                        listOf(false, false, false),
                        listOf(false, true, false),
                        listOf(true, false, false),
                        listOf(true, true, false),
                    ),
                    assignments,
                )
            }
        }
    }

    @Test
    fun `zero sum recovery should find channels on either side of the row`() {
        val sum = "constraint int_lin_le_reif([2, 3], [x, y], 0, r);"
        val channels = "constraint bool2int(a, x); constraint bool2int(b, y);"
        for (constraints in listOf("$sum $channels", "$channels $sum")) {
            val source = parseFlatZinc(
                """
                var bool: a;
                var bool: b;
                var bool: r;
                var 0..1: x;
                var 0..1: y;
                $constraints
                solve satisfy;
                """.trimIndent(),
            ).problem

            val prepared = Presolver.runSource(source, recovery).problem

            assertEquals(3, source.factors.count { it is Linear && it.isEquivalent })
            assertEquals(2, prepared.factors.count { it is Linear && it.isEquivalent })
        }
    }

    @Test
    fun `reified nonnegative zero sums should preserve every Boolean assignment`() {
        for (op in listOf("le", "eq")) {
            val assignments = channelledAssignments("constraint int_lin_${op}_reif([2, 3, 0], [x, x, y], 0, r);")

            assertEquals(
                setOf(
                    listOf(false, false, true),
                    listOf(false, true, true),
                    listOf(true, false, false),
                    listOf(true, true, false),
                ),
                assignments,
            )
        }
    }

    @Test
    fun `a zero sum should respect oppositely oriented channels of one Boolean`() {
        val assignments = presolvedAssignments(
            """
            var bool: a;
            var bool: r;
            var 0..1: x;
            var 0..1: y;
            constraint int_lin_eq_reif([1], [x], 0, a);
            constraint bool2int(a, y);
            constraint int_lin_eq_reif([1, 1], [x, y], 0, r);
            solve satisfy;
            """.trimIndent(),
            "a", "r",
        )

        assertEquals(setOf(listOf(false, false), listOf(true, false)), assignments)
    }

    @Test
    fun `signed sums should preserve cancellation between Boolean channels`() {
        val assignments = presolvedAssignments(
            """
            var bool: a;
            var bool: b;
            var 0..1: x;
            var 0..1: y;
            constraint bool2int(a, x);
            constraint bool2int(b, y);
            constraint int_lin_eq([1, -1], [x, y], 0);
            solve satisfy;
            """.trimIndent(),
            "a", "b",
        )

        assertEquals(setOf(listOf(false, false), listOf(true, true)), assignments)
    }

    @Test
    fun `unreified zero sums should pin only nonzero weighted channels`() {
        val assignments = presolvedAssignments(
            """
            var bool: a;
            var bool: b;
            var 0..1: x;
            var 0..1: y;
            constraint int_lin_le([3, 0], [x, y], 0);
            constraint bool2int(a, x);
            constraint bool2int(b, y);
            solve satisfy;
            """.trimIndent(),
            "a", "b",
        )

        assertEquals(setOf(listOf(false, false), listOf(false, true)), assignments)
    }

    @Test
    fun `square propagation should retain source witnesses when corner products overflow`() {
        val parsed = parseFlatZinc(
            "var 2900000000..4000000000: x; " +
                "constraint int_times(x, x, 9000000000000000000); solve satisfy;",
        )
        val baked = parsed.problem.bake()
        val variable = parsed.intVarsByName.getValue("x")

        val pins = LocalSearchModel.of(baked).pinsUnder(Assumptions.None.withInt(variable, 3000000000))

        assertNotNull(pins)
    }

    @Test
    fun `binary extrema should retain native operands with result aliases`() {
        for (name in listOf("int_min", "int_max")) {
            val program =
                parseFlatZinc(
                    """
                var 0..2: x;
                var 1..1: y;
                constraint $name(x, y, x);
                solve satisfy;
                    """.trimIndent(),
                )
            val factor = program.problem.factors.filterIsInstance<ArrayMinMax>().single()

            assertEquals(listOf(0, 1), factor.xs.toList())
            assertEquals(0, factor.result)
            val sample = assertIs<SolveResult.Sat>(program.solve()).assignment
            assertEquals(
                sample.ints[0],
                if (name == "int_max") {
                    maxOf(sample.ints[0], 1L)
                } else {
                    minOf(sample.ints[0], 1L)
                },
            )
        }
    }

    @Test
    fun `array extrema and selection should retain correlated native factors`() {
        val program =
            parseFlatZinc(
                """
            var 1..2: i;
            var 0..2: x;
            var 0..2: y;
            var 0..2: m;
            constraint array_int_maximum(m, [x, y, x]);
            constraint array_var_int_element(i, [x, y], m);
            constraint int_eq(x, 0);
            constraint int_eq(y, 2);
            solve satisfy;
                """.trimIndent(),
            )

        assertEquals(1, program.problem.factors.filterIsInstance<ArrayMinMax>().size)
        assertEquals(1, program.problem.factors.filterIsInstance<Element>().single().indexOffset)
        val sample = assertIs<SolveResult.Sat>(program.solve()).assignment
        assertEquals(2L, sample.ints[0])
        assertEquals(2L, sample.ints[3])
    }

    @Test
    fun `half reified integer constraints should lower directly to implied linear rows without auxiliary bools`() {
        val program = parseFlatZinc(
            """
            var bool: b;
            var 0..5: x;
            var 0..5: y;
            constraint int_le_imp(x, y, b);
            constraint int_eq_imp(x, 2, b);
            constraint int_lin_le_imp([2, 3], [x, y], 10, b);
            constraint int_lin_eq_imp([1, 1], [x, y], 5, b);
            constraint int_lin_ne_imp([1, -1], [x, y], 0, b);
            solve satisfy;
            """.trimIndent(),
        )

        assertEquals(1, program.problem.numBoolVars)
        assertEquals(5, program.problem.factors.size)
        for (factor in program.problem.factors) {
            val linear = assertIs<Linear>(factor)
            assertEquals(Linear.Reification.IMPLIED, linear.reification)
            assertEquals(0, linear.activatorBoolVar)
        }
        val unary = assertIs<Linear>(program.problem.factors[1])
        assertEquals(1, unary.vars.size)
    }

    @Test
    fun `half reified integer constraints should enumerate exact solutions for all comparison operators`() {
        val cases = listOf(
            "int_eq_imp(x, y, b)" to { x: Long, y: Long -> x == y },
            "int_ne_imp(x, y, b)" to { x: Long, y: Long -> x != y },
            "int_le_imp(x, y, b)" to { x: Long, y: Long -> x <= y },
            "int_lt_imp(x, y, b)" to { x: Long, y: Long -> x < y },
            "int_ge_imp(x, y, b)" to { x: Long, y: Long -> x >= y },
            "int_gt_imp(x, y, b)" to { x: Long, y: Long -> x > y },
            "int_lt_imp(x, 1, b)" to { x: Long, _: Long -> x < 1L },
            "int_gt_imp(x, 1, b)" to { x: Long, _: Long -> x > 1L },
            "int_lt_imp(1, y, b)" to { _: Long, y: Long -> 1L < y },
            "int_gt_imp(1, y, b)" to { _: Long, y: Long -> 1L > y },
            "int_le_imp(1, y, b)" to { _: Long, y: Long -> 1L <= y },
            "int_ge_imp(1, y, b)" to { _: Long, y: Long -> 1L >= y },
            "int_lin_le_imp([2, -1], [x, y], 1, b)" to { x: Long, y: Long -> 2L * x - y <= 1L },
            "int_lin_eq_imp([1, 1], [x, y], 2, b)" to { x: Long, y: Long -> x + y == 2L },
            "int_lin_ne_imp([1, 1], [x, y], 2, b)" to { x: Long, y: Long -> x + y != 2L },
        )
        for ((constraint, holds) in cases) {
            val program = parseFlatZinc(
                """
                var bool: b;
                var 0..2: x;
                var 0..2: y;
                constraint $constraint;
                solve satisfy;
                """.trimIndent(),
            )
            val bVar = program.boolVarsByName.getValue("b")
            val xVar = program.intVarsByName.getValue("x")
            val yVar = program.intVarsByName.getValue("y")
            val actual = BacktrackSolver(program.problem.bake()).enumerate(BacktrackParams(randomSeed = 0L))
                .map { Triple(it.bools[bVar], it.ints[xVar], it.ints[yVar]) }
                .toSet()
            val expected = buildSet {
                for (b in listOf(false, true)) {
                    for (x in 0L..2L) {
                        for (y in 0L..2L) {
                            if (!b || holds(x, y)) add(Triple(b, x, y))
                        }
                    }
                }
            }

            assertEquals(expected, actual, constraint)
        }
    }

    @Test
    fun `int_mod of minimum signed word by minus one should allow zero remainder`() {
        val program = parseFlatZinc(
            """
            constraint int_mod(-9223372036854775808, -1, 0);
            solve satisfy;
            """.trimIndent(),
        )

        assertIs<SolveResult.Sat>(program.solve())
    }

    @Test
    fun `int_mod of minimum signed word by variable divisor should allow minus one and forbid zero`() {
        val program = parseFlatZinc(
            """
            var -9223372036854775808..-9223372036854775807: a;
            var -1..0: b;
            var -1..1: r;
            constraint int_mod(a, b, r);
            solve satisfy;
            """.trimIndent(),
        )
        val aVar = program.intVarsByName.getValue("a")
        val bVar = program.intVarsByName.getValue("b")
        val rVar = program.intVarsByName.getValue("r")

        val actual = BacktrackSolver(program.problem.bake()).enumerate(BacktrackParams(randomSeed = 0L))
            .map { Triple(it.ints[aVar], it.ints[bVar], it.ints[rVar]) }
            .toSet()

        assertEquals(setOf(Triple(Long.MIN_VALUE, -1L, 0L), Triple(Long.MIN_VALUE + 1L, -1L, 0L)), actual)
    }

    @Test
    fun `int_mod followed by int_div of minimum signed word by minus one should stay unsatisfiable`() {
        val program = parseFlatZinc(
            """
            var -9223372036854775808..-9223372036854775808: a;
            var -1..-1: b;
            var 0..0: r;
            var -9223372036854775808..9223372036854775807: q;
            constraint int_mod(a, b, r);
            constraint int_div(a, b, q);
            solve satisfy;
            """.trimIndent(),
        )

        assertIs<SolveResult.Unsat>(program.solve())
    }

    @Test
    fun `bool_lin_eq should allow a variable right hand side`() {
        val simple = parseFlatZinc("var 0..1: x; constraint bool_lin_eq([1], [true], x); solve satisfy;")
        val xSimple = simple.intVarsByName.getValue("x")
        val simpleSample = BacktrackSolver(simple.problem.bake()).enumerate(BacktrackParams(randomSeed = 0L)).single()
        assertEquals(1L, simpleSample.ints[xSimple])

        val weighted = parseFlatZinc(
            """
            var bool: a;
            var bool: b;
            var -5..5: x;
            constraint bool_lin_eq([2, -3], [a, b], x);
            solve satisfy;
            """.trimIndent(),
        )
        val aVar = weighted.boolVarsByName.getValue("a")
        val bVar = weighted.boolVarsByName.getValue("b")
        val xVar = weighted.intVarsByName.getValue("x")
        val actual = BacktrackSolver(weighted.problem.bake()).enumerate(BacktrackParams(randomSeed = 0L))
            .map { Triple(it.bools[aVar], it.bools[bVar], it.ints[xVar]) }
            .toSet()
        assertEquals(
            setOf(
                Triple(false, false, 0L),
                Triple(true, false, 2L),
                Triple(false, true, -3L),
                Triple(true, true, -1L),
            ),
            actual,
        )

        val empty = parseFlatZinc("var -1..1: x; constraint bool_lin_eq([], [], x); solve satisfy;")
        val emptySample = BacktrackSolver(empty.problem.bake()).enumerate(BacktrackParams(randomSeed = 0L)).single()
        assertEquals(0L, emptySample.ints[empty.intVarsByName.getValue("x")])
    }

    @Test
    fun `bool_lin_le should reject a variable right hand side`() {
        assertFailsWith<FlatZincParseException> {
            parseFlatZinc("var 0..1: x; constraint bool_lin_le([1], [true], x); solve satisfy;")
        }
    }

    @Test
    fun `empty integer and Boolean element arrays should lower to a contradiction`() {
        val cases = listOf(
            "constraint array_int_element(1, [], 1); solve satisfy;",
            "var 1..2: i; var 0..1: x; constraint array_var_int_element(i, [], x); solve satisfy;",
            "constraint array_bool_element(1, [], true); solve satisfy;",
            "var 1..2: i; var bool: b; constraint array_var_bool_element(i, [], b); solve satisfy;",
        )
        for (source in cases) {
            assertIs<SolveResult.Unsat>(solveFlatZinc(source), source)
        }
    }

    @Test
    fun `empty integer and Boolean linear sums should compare zero against the bound`() {
        val cases = listOf(
            "constraint int_lin_eq([], [], 0); solve satisfy;" to true,
            "constraint int_lin_ne([], [], 1); solve satisfy;" to true,
            "constraint int_lin_le([], [], 0); solve satisfy;" to true,
            "constraint bool_lin_eq([], [], 0); solve satisfy;" to true,
            "constraint bool_lin_le([], [], 0); solve satisfy;" to true,
            "constraint int_lin_eq_reif([], [], 0, true); solve satisfy;" to true,
            "constraint int_lin_ne_reif([], [], 0, false); solve satisfy;" to true,
            "constraint int_lin_le_reif([], [], -1, false); solve satisfy;" to true,
            "constraint int_lin_eq_imp([], [], 0, true); solve satisfy;" to true,
            "constraint int_lin_eq_imp([], [], 1, false); solve satisfy;" to true,
            "constraint int_lin_eq([], [], 1); solve satisfy;" to false,
            "constraint int_lin_ne([], [], 0); solve satisfy;" to false,
            "constraint int_lin_le([], [], -1); solve satisfy;" to false,
            "constraint bool_lin_eq([], [], 1); solve satisfy;" to false,
            "constraint bool_lin_le([], [], -1); solve satisfy;" to false,
            "constraint int_lin_eq_reif([], [], 1, true); solve satisfy;" to false,
            "constraint int_lin_eq_imp([], [], 1, true); solve satisfy;" to false,
        )
        for ((source, expectSat) in cases) {
            val result = solveFlatZinc(source)
            if (expectSat) assertIs<SolveResult.Sat>(result, source) else assertIs<SolveResult.Unsat>(result, source)
        }
    }

    // The values that the solutions of the presolved model give the named Boolean variables.
    private fun presolvedAssignments(source: String, vararg names: String): Set<List<Boolean>> {
        val program = parseFlatZinc(source)
        val prepared = Presolver.runSource(program.problem, recovery).problem
        return BacktrackSolver(prepared.bake()).enumerate(BacktrackParams(randomSeed = 0L))
            .map { sample -> names.map { sample.bools[program.boolVarsByName.getValue(it)] } }
            .toSet()
    }

    // The values of a, b and the reified row r, where the integers x and y channel a and b.
    private fun channelledAssignments(row: String) = presolvedAssignments(
        """
        var bool: a;
        var bool: b;
        var bool: r;
        var 0..1: x;
        var 0..1: y;
        $row
        constraint bool2int(a, x);
        constraint bool2int(b, y);
        solve satisfy;
        """.trimIndent(),
        "a", "b", "r",
    )
}
