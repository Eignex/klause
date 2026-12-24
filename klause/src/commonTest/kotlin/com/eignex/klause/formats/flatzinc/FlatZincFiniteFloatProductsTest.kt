package com.eignex.klause.formats.flatzinc

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.factor.arithmetic.RealFiniteDomain
import com.eignex.klause.factor.table.Element
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SourceFormat
import com.eignex.klause.ir.SourceSemantics
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.presolve.linear.withFiniteFloatChoices
import com.eignex.klause.result.SolveResult
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.solveSample
import com.eignex.klause.solver.source
import com.eignex.klause.solver.validation.capturedRealAcceptance
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import com.eignex.util.numbers.bigIntOf
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class FlatZincFiniteFloatProductsTest {
    @Test
    fun `finite products should retain source relations during parse and infer choices in preparation`() {
        for (operands in listOf("x, y", "y, x")) {
            val program =
                parseFlatZinc(
                    """
                var 1..2: i;
                var float: x;
                var float: y;
                var float: z;
                constraint array_float_element(i, [0.125, 0.375], x);
                constraint float_times($operands, z);
                solve satisfy;
                    """.trimIndent(),
                    exactFloats = true,
                )

            val rawProduct = program.problem.factors.filterIsInstance<Product>().single { it.isReal }
            assertNull(rawProduct.finiteChoices)
            assertEquals(0, program.problem.factors.filterIsInstance<RealFiniteDomain>().size)

            val prepared = assertNotNull(program.problem.withFiniteFloatChoices(ExecutionControl.Never))
            val product = prepared.factors.filterIsInstance<Product>().single { it.isReal }

            val names = operands.split(", ")
            assertEquals(program.floatVarsByName.getValue(names[0]).varId, product.a)
            assertEquals(program.floatVarsByName.getValue(names[1]).varId, product.b)
            assertEquals(2, product.finiteChoices?.size)
            assertFalse(requireNotNull(product.finiteChoices).hasGuards)
            assertEquals(1, prepared.factors.filterIsInstance<RealFiniteDomain>().size)
        }
    }

    @Test
    fun `unrepresentable integer float operands should decline before rounding`() {
        for (value in listOf(9007199254740993L, Long.MAX_VALUE)) {
            val sources = listOf(
                "constraint float_times($value, 1.0, 0.0); solve satisfy;",
                "int: n = $value; constraint float_times(n, 1.0, 0.0); solve satisfy;",
            )
            for (source in sources) {
                assertFailsWith<UnsupportedFlatZincException> { parseFlatZinc(source, exactFloats = true) }
            }
        }
    }

    @Test
    fun `literal products should not round exact source equalities`() {
        for ((a, output, valid) in listOf(Triple(0.5, 0.25, true), Triple(0.1, 0.010000000000000002, false))) {
            val program = parseFlatZinc(
                "var $output..$output: z; constraint float_times($a, $a, z); solve satisfy;",
                exactFloats = true,
            )

            val result = BacktrackSolver.source(program.problem).solveSample(BacktrackParams(randomSeed = 0L))

            if (valid) assertIs<SolveResult.Sat>(result) else assertIs<SolveResult.Unsat>(result)
        }
    }

    @Test
    fun `a variable zero denominator should not divide zero`() {
        val program = parseFlatZinc(
            """
            var 1..1: i;
            var float: denominator;
            var float: quotient;
            constraint float_div(0.0, denominator, quotient);
            constraint array_float_element(i, [0.0], denominator);
            solve satisfy;
            """.trimIndent(),
            exactFloats = true,
        )

        val result = BacktrackSolver.source(program.problem).solveSample(BacktrackParams(randomSeed = 0L))

        assertIs<SolveResult.Unsat>(result)
    }

    @Test
    fun `disjunctions should preserve finite products through float and boolean aliases`() {
        val program = parseFlatZinc(
            """
            var 0.0..1.0: x;
            var 0.0..1.0: y;
            var 0.0..1.0: z :: output_var;
            array[1..1] of var float: values = [x];
            var bool: a;
            var bool: b;
            var bool: alias = b;
            array[1..2] of var bool: guards = [a, b];
            constraint array_bool_or(guards, true);
            constraint float_times(y, values[1], z);
            constraint float_eq(y, 0.5);
            constraint bool_eq(b, true);
            constraint float_eq_reif(0.125, x, guards[1]);
            constraint float_eq_reif(values[1], 0.375, alias);
            solve satisfy;
            """.trimIndent(),
            exactFloats = true,
        )

        val result = BacktrackSolver.source(program.problem).solveSample(BacktrackParams(randomSeed = 0L))

        val assignment = assertIs<SolveResult.Sat>(result).assignment
        assertTrue("z = 0.1875;" in writeFlatZincSolution(program, assignment))
    }

    @Test
    fun `disjoint disjunction and array choices should be unsatisfiable`() {
        val program = parseFlatZinc(
            """
            var float: x;
            var bool: a;
            var bool: b;
            var 1..1: i;
            constraint bool_clause([a, b], []);
            constraint array_float_element(i, [0.5], x);
            constraint float_eq_reif(x, 0.125, a);
            constraint float_eq_reif(x, 0.375, b);
            solve satisfy;
            """.trimIndent(),
        )

        assertIs<SolveResult.Unsat>(
            BacktrackSolver.source(program.problem).solveSample(BacktrackParams(randomSeed = 0L)),
        )
    }

    @Test
    fun `selecting a finite float value should pin the chosen coordinate`() {
        for (count in listOf(3, 6)) {
            val entries = (1..count).joinToString(", ") { "$it.0" }
            val sources = listOf(
                "var 1..1: i; var float: x; constraint array_float_element(i, [$entries], x); solve satisfy;",
                "var 1..$count: n; var float: x; constraint int2float(n, x); constraint int_eq(n, 1); solve satisfy;",
            )
            for (source in sources) {
                val program = parseFlatZinc(source, exactFloats = true)
                val result = assertIs<SolveResult.Sat>(
                    BacktrackSolver.source(program.problem).solveSample(BacktrackParams(randomSeed = 0L)),
                )
                assertEquals(1.0, result.assignment.approximateRealValue(program.floatVarsByName.getValue("x").varId))
            }
        }
    }

    @Test
    fun `signed zeros should share a finite choice`() {
        val program = parseFlatZinc(
            """
            var 1..2: i;
            var float: x;
            constraint array_float_element(i, [0.0, -0.0], x);
            solve satisfy;
            """.trimIndent(),
        )

        val result = BacktrackSolver.source(program.problem).solveSample(BacktrackParams(randomSeed = 0L))

        assertIs<SolveResult.Sat>(result)
    }

    @Test
    fun `disjoint constant arrays should have no common finite float choice`() {
        val program = parseFlatZinc(
            """
            var 1..1: i;
            var float: x;
            constraint array_float_element(i, [1.0], x);
            constraint array_float_element(i, [2.0], x);
            solve satisfy;
            """.trimIndent(),
        )

        assertIs<SolveResult.Unsat>(
            BacktrackSolver.source(program.problem).solveSample(BacktrackParams(randomSeed = 0L)),
        )
    }

    @Test
    fun `products should preserve selected float values through array aliases in either operand`() {
        for (operands in listOf("values[1], y", "y, values[1]")) {
            val program = parseFlatZinc(
                """
                var 1..2: i = 2;
                var 0.0..1.0: x;
                array[1..1] of var float: values = [x];
                var 0.0..1.0: y;
                var 0.0..1.0: z :: output_var;
                constraint float_times($operands, z);
                constraint array_float_element(i, [0.125, 0.375], x);
                constraint float_eq(y, 0.5);
                solve satisfy;
                """.trimIndent(),
                exactFloats = true,
            )

            val result = BacktrackSolver.source(program.problem).solveSample(BacktrackParams(randomSeed = 0L))

            val assignment = assertIs<SolveResult.Sat>(result).assignment
            assertTrue("z = 0.1875;" in writeFlatZincSolution(program, assignment))
        }
    }

    @Test
    fun `a product chain should retain exact intermediate values`() {
        val program = parseFlatZinc(
            """
            var 1..1: i;
            var float: x;
            var float: y;
            var float: rate;
            var float: intermediate;
            var float: z :: output_var;
            constraint float_times(intermediate, rate, z);
            constraint float_times(x, y, intermediate);
            constraint array_float_element(i, [0.125], x);
            constraint array_float_element(i, [0.375], y);
            constraint array_float_element(i, [0.5], rate);
            solve satisfy;
            """.trimIndent(),
            exactFloats = true,
        )

        val result = BacktrackSolver.source(program.problem).solveSample(BacktrackParams(randomSeed = 0L))

        val assignment = assertIs<SolveResult.Sat>(result).assignment
        assertTrue("z = 0.0234375;" in writeFlatZincSolution(program, assignment))
    }

    @Test
    fun `a singleton float domain should support a constant product result`() {
        for (exact in listOf(false, true)) {
            val program = parseFlatZinc(
                """
                var 2.0..2.0: x;
                var float: y :: output_var;
                constraint float_times(x, y, 6.0);
                solve satisfy;
                """.trimIndent(),
                exactFloats = exact,
            )

            val result = BacktrackSolver.source(program.problem).solveSample(BacktrackParams(randomSeed = 0L))

            val assignment = assertIs<SolveResult.Sat>(result).assignment
            assertTrue("y = 3.0;" in writeFlatZincSolution(program, assignment))
        }
    }

    @Test
    fun `large element arrays should intersect in near linear time and stop cleanly when cancelled`() {
        val size = 2000
        val left = (1..size).joinToString(", ") { "$it.0" }
        val right = (size downTo 1).joinToString(", ") { "${it + size - 1}.0" }
        val program = parseFlatZinc(
            """
            var 1..$size: i;
            var 1..$size: j;
            var float: x;
            constraint array_float_element(i, [$left], x);
            constraint array_float_element(j, [$right], x);
            solve satisfy;
            """.trimIndent(),
            exactFloats = true,
        )
        assertEquals(0, program.problem.factors.filterIsInstance<RealFiniteDomain>().size)

        var polls = 0
        val cancelled = program.problem.withFiniteFloatChoices(ExecutionControl { ++polls > 2 })
        assertNull(cancelled)

        val prepared = assertNotNull(program.problem.withFiniteFloatChoices(ExecutionControl.Never))
        val domain = prepared.factors.filterIsInstance<RealFiniteDomain>().single()
        assertEquals(1, domain.size)
        assertEquals(size.toDouble(), domain.valueAt(0))
    }

    @Test
    fun `scaled mixed rows under positive tolerance should not substitute integer operands into real products`() {
        for (format in listOf(SourceFormat.MPS, SourceFormat.FLATZINC)) {
            val semantics = SourceSemantics(
                format = format,
                feasibilityTolerance = SourceTolerance(
                    absolute = SemanticRational.of(bigIntOf(1L), bigIntOf(10_000_000L)),
                ),
            ).resolve()
            assertTrue(semantics.relaxesFeasibility)
            val problem = Problem(
                numBoolVars = 0,
                numIntVars = 1,
                intDomains = arrayOf(IntDomain(1, 1)),
                factors = arrayOf(
                    Linear(intArrayOf(0), doubleArrayOf(1e-8), intArrayOf(0), doubleArrayOf(-1e-8), LinearOp.EQ, 0.0),
                    Product.real(0, 1, 2),
                ),
                numRealVars = 3,
                realLower = doubleArrayOf(1.0, 9.0, 11.0),
                realUpper = doubleArrayOf(2.0, 11.0, 11.0),
                semantics = semantics,
            )

            assertNull(problem.withFiniteFloatChoices(ExecutionControl.Never))
        }
    }

    @Test
    fun `overlapping numerical finite real domains should remain satisfiable`() {
        val semantics = SourceSemantics(
            format = SourceFormat.MPS,
            feasibilityTolerance = SourceTolerance(
                absolute = SemanticRational.of(bigIntOf(1L), bigIntOf(10_000_000L)),
            ),
        ).resolve()
        val problem = Problem(
            numBoolVars = 0,
            numIntVars = 0,
            intDomains = emptyArray(),
            factors = arrayOf(
                RealFiniteDomain(0, doubleArrayOf(1.0)),
                RealFiniteDomain(0, doubleArrayOf(1.00000001)),
            ),
            numRealVars = 1,
            realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(2.0),
            semantics = semantics,
        )

        assertNull(problem.withFiniteFloatChoices(ExecutionControl.Never))
        val accepts = assertNotNull(capturedRealAcceptance(problem, ExecutionControl.Never))
        assertTrue(accepts(Sample(booleanArrayOf(), longArrayOf(), doubleArrayOf(1.0))))

        val fzn = parseFlatZinc(
            """
            var 1..1: i;
            var 1..1: j;
            var float: x;
            constraint array_float_element(i, [1.0], x);
            constraint array_float_element(j, [1.00000001], x);
            solve satisfy;
            """.trimIndent(),
        )
        assertIs<SolveResult.Sat>(BacktrackSolver.source(fzn.problem).solveSample(BacktrackParams(randomSeed = 0L)))
    }

    @Test
    fun `product choice materialization should charge payload size and stop on exhaustion`() {
        val count = 128
        val entries = (1..count).joinToString(", ") { "$it.0" }
        val program = parseFlatZinc(
            """
            var 1..$count: i;
            var float: x;
            var float: y;
            var float: z;
            constraint array_float_element(i, [$entries], x);
            constraint float_times(x, y, z);
            solve satisfy;
            """.trimIndent(),
            exactFloats = true,
        )
        var charged = 0L
        val control = ExecutionControl(
            cancellationPredicate = { charged >= count.toLong() * 2L },
            accounting = WorkMeter { units -> charged += units },
        )

        assertNull(program.problem.withFiniteFloatChoices(control))
        assertTrue(charged >= count.toLong() * 2L)
    }

    @Test
    fun `numerical real finite domains should not replace product operands with nominal members`() {
        val semantics = SourceSemantics(
            format = SourceFormat.MPS,
            feasibilityTolerance = SourceTolerance(
                absolute = SemanticRational.of(bigIntOf(1L), bigIntOf(10_000_000L)),
            ),
        ).resolve()
        val problem = Problem(
            numBoolVars = 0,
            numIntVars = 0,
            intDomains = emptyArray(),
            factors = arrayOf(
                RealFiniteDomain(0, doubleArrayOf(1.0)),
                Product.real(0, 1, 2),
            ),
            numRealVars = 3,
            realLower = doubleArrayOf(0.0, 134_217_728.0, 134_217_732.0),
            realUpper = doubleArrayOf(2.0, 134_217_729.0, 134_217_732.0),
            semantics = semantics,
        )

        assertNull(problem.withFiniteFloatChoices(ExecutionControl.Never))
        val accepts = assertNotNull(capturedRealAcceptance(problem, ExecutionControl.Never))
        val x = 1.0 + 1.0 / 33_554_432.0
        val y = 134_217_728.0
        assertTrue(accepts(Sample(booleanArrayOf(), longArrayOf(), doubleArrayOf(x, y, x * y))))
    }

    @Test
    fun `a numerical product should scale the slack of its converted or selected operand`() {
        val sources = listOf(
            "var 1..1: i; var 100.0..100.0: y; constraint int2float(i, x);" to true,
            "var 1..1: i; var 100.0..100.0: y; constraint array_float_element(i, [1.0], x);" to true,
            "var 1..2: i; var 100.0..101.0: y; constraint array_float_element(i, [0.5, 1.0], x);" to false,
            "var 1..2: i; var 100.0..100.0: y; constraint array_float_element(i, [0.5, 1.0], x);" to true,
        )
        for ((declarations, satisfiable) in sources) {
            val bounds = if (satisfiable) "100.000004..200.0" else "101.1..200.0"
            val program = parseFlatZinc(
                "var float: x; var $bounds: z; $declarations constraint float_times(x, y, z); solve satisfy;",
            )

            val result = BacktrackSolver.source(program.problem).solveSample(BacktrackParams(randomSeed = 0L))

            if (satisfiable) assertIs<SolveResult.Sat>(result, declarations)
            else assertIs<SolveResult.Unsat>(result, declarations)
        }
    }

    @Test
    fun `a numerical product should scale the slack of a selected variable entry`() {
        val semantics = SourceSemantics(
            format = SourceFormat.FLATZINC,
            feasibilityTolerance = SourceTolerance(
                absolute = SemanticRational.of(bigIntOf(1L), bigIntOf(10_000_000L)),
            ),
        ).resolve()
        val problem = Problem(
            numBoolVars = 0,
            numIntVars = 1,
            intDomains = arrayOf(IntDomain(1, 2)),
            factors = arrayOf(Element.real(0, 0, intArrayOf(3, 4)), Product.real(0, 1, 2)),
            numRealVars = 5,
            realLower = doubleArrayOf(0.0, 100.0, 100.000004, 0.5, 1.0),
            realUpper = doubleArrayOf(2.0, 100.0, 200.0, 0.5, 1.0),
            semantics = semantics,
        )

        val result = BacktrackSolver.source(problem).solveSample(BacktrackParams(randomSeed = 0L))

        assertIs<SolveResult.Sat>(result)
    }
}
