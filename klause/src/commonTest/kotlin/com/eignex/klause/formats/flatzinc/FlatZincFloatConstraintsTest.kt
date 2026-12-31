package com.eignex.klause.formats.flatzinc

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.lp.bounding.withLp
import com.eignex.klause.propagation.bake
import com.eignex.klause.result.SolveResult
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs
import kotlin.test.assertTrue

class FlatZincFloatConstraintsTest {

    @Test
    fun `false float constant comparison should be unsat`() {
        val src = """
            constraint float_le(5.0, 3.0);
            solve satisfy;
        """.trimIndent()
        assertIs<SolveResult.Unsat>(solveFlatZinc(src))
    }

    @Test
    fun `float powers should reject variable negative and fractional exponents`() {
        for (exponent in listOf("y", "-1.0", "0.5")) {
            assertFailsWith<UnsupportedFlatZincException> {
                parseFlatZinc(
                    "var -3.0..3.0: x; var 0.0..2.0: y; " +
                        "constraint float_pow(x, $exponent, 4.0); solve satisfy;",
                    exactFloats = true,
                )
            }
        }
    }

    @Test
    fun `float range should reject an unrepresentable integer upper endpoint`() {
        for (upper in listOf("9007199254740993", "9007199254740995", "9223372036854775807")) {
            assertFailsWith<UnsupportedFlatZincException> {
                parseFlatZinc(
                    "var 0.0..$upper: x; constraint float_eq(x, 9007199254740996.0); solve satisfy;",
                    exactFloats = true,
                )
            }
        }
    }

    @Test
    fun `float range should accept an exact binary64 integer upper endpoint`() {
        val program = parseFlatZinc(
            "var 0.0..9007199254740994: x; constraint float_eq(x, 9007199254740994.0); solve satisfy;",
            exactFloats = true,
        )

        val result = assertIs<SolveResult.Sat>(program.solve())

        assertEquals(9007199254740994.0, result.assignment.reals[0])
    }

    @Test
    fun `int2float should accept float array accesses and float constants`() {
        val satCases = listOf(
            """
            array[1..2] of var 0.0..5.0: fs;
            var 1..5: x;
            constraint int2float(x, fs[1]);
            constraint float_eq(fs[1], 3.0);
            solve satisfy;
            """.trimIndent() to 3L,
            """
            var 1..5: x;
            constraint int2float(x, 4.0);
            solve satisfy;
            """.trimIndent() to 4L,
            """
            float: target = 2.0;
            var 1..5: x;
            constraint int2float(x, target);
            solve satisfy;
            """.trimIndent() to 2L,
        )
        for ((src, expected) in satCases) {
            val program = parseFlatZinc(src)
            val result = assertIs<SolveResult.Sat>(program.solve(), src)
            assertEquals(expected, result.assignment.ints[program.intVarsByName.getValue("x")], src)
        }
        assertIs<SolveResult.Unsat>(
            solveFlatZinc("var 1..5: x; constraint int2float(x, 2.5); solve satisfy;"),
        )
    }

    @Test
    fun `constant float_times should fold to linear equality in numerical and exact modes`() {
        val src = """
            var 0.0..20.0: z;
            constraint float_times(2.5, 4.0, z);
            solve satisfy;
        """.trimIndent()
        for (exact in listOf(false, true)) {
            val program = parseFlatZinc(src, exactFloats = exact)
            assertEquals(0, program.problem.factors.filterIsInstance<Product>().size)
            val result = assertIs<SolveResult.Sat>(program.solve())
            assertEquals(10.0, result.assignment.reals[0])
        }

        val exactDecimal = parseFlatZinc(
            """
            var 0.0..1.0: z;
            constraint float_times(0.1, 0.2, z);
            solve satisfy;
            """.trimIndent(),
            exactFloats = true,
        )
        assertEquals(0, exactDecimal.problem.factors.filterIsInstance<Product>().size)
        val exactSat = assertIs<SolveResult.Sat>(exactDecimal.solve())
        val exactZ = requireNotNull(exactSat.assignment.exactReals)[0]
        val expectedExact = checkNotNull(BigFraction.ofDouble(0.1)) * checkNotNull(BigFraction.ofDouble(0.2))
        assertEquals(expectedExact, exactZ)
        assertTrue(expectedExact != BigFraction.ofDouble(0.1 * 0.2))

        val inexactSrc = """
            constraint float_times(10000000001.0, 10000000001.0, 100000000019999997952.0);
            solve satisfy;
        """.trimIndent()
        val inexactNumerical = parseFlatZinc(inexactSrc, exactFloats = false)
        assertEquals(1, inexactNumerical.problem.factors.filterIsInstance<Product>().size)
        assertIs<SolveResult.Unknown>(inexactNumerical.solve())
        assertIs<SolveResult.Unsat>(parseFlatZinc(inexactSrc, exactFloats = true).solve())

        val relativeTol = SemanticOverrides(
            feasibilityTolerance = SourceTolerance(
                relative = SemanticRational.of(BIG_ONE, bigIntOf(1000L)),
            ),
        )
        val relSrc = """
            var 1.0015..1.0015: c;
            constraint float_times(1.0, 1.0, c);
            solve satisfy;
        """.trimIndent()
        val withRelative = parseFlatZinc(relSrc, semanticOverrides = relativeTol)
        assertEquals(1, withRelative.problem.factors.filterIsInstance<Product>().size)
        assertTrue(withRelative.solve() !is SolveResult.Unsat)
        val withoutRelative = parseFlatZinc(relSrc)
        assertEquals(0, withoutRelative.problem.factors.filterIsInstance<Product>().size)
        assertIs<SolveResult.Unsat>(withoutRelative.solve())
    }

    @Test
    fun `repeated FlatZinc constants should reuse cached columns without polluting disjoint aliases`() {
        val reused = parseFlatZinc(
            """
            var bool: b0;
            var 0..5: x;
            var 0..5: y;
            var 0.0..5.0: a = 2.0;
            var 0.0..5.0: b = 2.0;
            var 0.0..5.0: f;
            var 0.0..5.0: g;
            constraint bool_clause([b0, true, true], [false, false]);
            constraint array_var_int_element(1, [x, 7, 7, 7], y);
            constraint float_times(f, g, 2.0);
            solve satisfy;
            """.trimIndent(),
        )
        // b0, const(true), const(false) -> 3 bool vars; x, y, const(1), const(7) -> 4 int vars;
        // f, g, const(2.0) -> 3 real vars (shared by a, b, and float_times).
        assertEquals(3, reused.problem.numBoolVars)
        assertEquals(4, reused.problem.numIntVars)
        assertEquals(3, reused.problem.numRealVars)

        val disjointAlias = parseFlatZinc(
            """
            var 0.0..1.0: a = 2.0;
            var 0.0..5.0: y;
            constraint float_eq(y, 2.0);
            solve satisfy;
            """.trimIndent(),
        )
        assertIs<SolveResult.Unsat>(disjointAlias.solve())
    }

    @Test
    fun `named float parameter arrays should be accepted in float linear constraints`() {
        for ((rhs, expectSat) in listOf("3.0" to true, "4.0" to false)) {
            val source = """
                array [1..2] of float: a = [1.0, 2.0];
                constraint float_lin_eq([1.0, 1.0], a, $rhs);
                solve satisfy;
            """.trimIndent()
            val result = solveFlatZinc(source)
            if (expectSat) assertIs<SolveResult.Sat>(result, rhs) else assertIs<SolveResult.Unsat>(result, rhs)
        }
    }

    @Test
    fun `named float parameter arrays should fold in float array extrema`() {
        val program = parseFlatZinc(
            """
            array [1..2] of float: a = [1.0, 2.0];
            var 0.0..5.0: r;
            constraint array_float_maximum(r, a);
            solve satisfy;
            """.trimIndent(),
        )
        val solved = assertIs<SolveResult.Sat>(program.solve())
        assertEquals(2.0, solved.assignment.reals[program.floatVarsByName.getValue("r").varId])
    }

    @Test
    fun `float division by zero constant should be unsatisfiable`() {
        for (source in listOf(
            "var 0.0..5.0: x; var 0.0..5.0: y; constraint float_div(x, 0.0, y); solve satisfy;",
            "var 0.0..5.0: y; constraint float_div(0.0, 0.0, y); solve satisfy;",
        )) {
            assertIs<SolveResult.Unsat>(solveFlatZinc(source), source)
        }
    }

    @Test
    fun `enumerating a model with int2float and float_ne_reif should list all solutions`() {
        val program = parseFlatZinc(
            """
            var 1..3: x :: output_var;
            var 0.0..3.0: y;
            var bool: b :: output_var;
            constraint int2float(x,y);
            constraint float_ne_reif(y,2.0,b);
            solve satisfy;
            """.trimIndent(),
        )
        val xVar = program.intVarsByName.getValue("x")
        val bVar = program.boolVarsByName.getValue("b")

        val actual = BacktrackSolver.withLp(program.problem.bake()).enumerate(BacktrackParams(randomSeed = 0L))
            .map { it.ints[xVar] to it.bools[bVar] }
            .toSet()

        assertEquals(setOf(1L to true, 2L to false, 3L to true), actual)
    }
}
