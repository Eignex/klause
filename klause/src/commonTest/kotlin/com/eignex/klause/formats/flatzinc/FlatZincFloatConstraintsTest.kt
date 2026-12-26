package com.eignex.klause.formats.flatzinc

import com.eignex.klause.result.SolveResult
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs
import kotlin.test.assertTrue

class FlatZincFloatConstraintsTest {

    @Test
    fun `purely linear float model should lower to continuous columns`() {
        val program = parseFlatZinc(
            """
            var 0.0..10.0: x;
            constraint float_lin_le([2.0], [x], 6.0);
            solve satisfy;
            """.trimIndent(),
            exactFloats = true,
        )
        assertEquals(1, program.problem.numRealVars)
        assertEquals(0, program.problem.numIntVars)
        val r = assertIs<SolveResult.Sat>(program.solve())
        val x = r.assignment.reals[0]
        assertTrue(2.0 * x <= 6.0 + 1e-6 && x in 0.0..10.0, "x=$x")
    }

    @Test
    fun `default float lowering should retain linear and nonlinear real coordinates`() {
        val program = parseFlatZinc(
            """
            var 0.0..10.0: x;
            var -5.0..5.0: z;
            var 0.0..5.0: w;
            constraint float_lin_le([1.0], [x], 5.0);
            constraint float_abs(z, w);
            solve satisfy;
            """.trimIndent(),
        )
        assertEquals(3, program.problem.numRealVars)
        assertEquals(0, program.problem.numIntVars)
    }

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
}
