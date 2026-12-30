package com.eignex.klause.formats.flatzinc

import com.eignex.klause.arithmetic.polynomial.AlgebraicArithmetic
import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.bnb.execute
import com.eignex.klause.bnb.optimal
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.propagation.bake
import com.eignex.klause.result.SolveResult
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.open.OpenTheoryAssignment
import com.eignex.klause.solver.open.OpenTheoryResult
import com.eignex.klause.solver.open.pipelineRequest
import com.eignex.klause.solver.pipeline.linear.OpenTheoryPipeline
import com.eignex.klause.solver.pipeline.polynomial.execute
import com.eignex.klause.solver.plan.ExecutionOperation
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.source.SourceAttachment
import com.eignex.klause.solver.validation.RealToleranceScope
import com.eignex.klause.solver.validation.acceptsPublished
import com.eignex.klause.solver.validation.decimalValue
import com.eignex.klause.solver.validation.publishableSample
import com.eignex.klause.theory.qfnra.ExactNraAssignment
import com.eignex.klause.util.AlgebraicReal
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.RationalInterval
import com.eignex.klause.util.RationalPolynomial
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.shl
import com.eignex.util.numbers.times
import kotlin.math.sqrt
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class FlatZincSolutionWriterTest {
    @Test
    fun `flat models without output items should write an empty solution block`() {
        val source = "constraint float_min(5.5, 3.3, 3.3); solve satisfy;"
        for (exactFloats in listOf(false, true)) {
            val program = parseFlatZinc(source, exactFloats = exactFloats)
            val problem = program.problem
            val sample = Sample(BooleanArray(problem.numBoolVars), LongArray(problem.numIntVars),
                problem.realLower.copyOf())

            val output = writeFlatZincSolution(program, sample)

            assertEquals(listOf("----------"), output.lineSequence().filter { it.isNotBlank() }
                .filterNot { it.startsWith('%') }.toList())
        }
    }

    @Test
    fun `valid decimal coordinates should need no adjustment allowance`() {
        val program = parseFlatZinc("var 0.0..2.0: x; solve satisfy;")

        val published = program.publishedReals({ error("no booleans") }, { error("no integers") },
            { 1.0 }, ExecutionControl { true })

        assertContentEquals(doubleArrayOf(1.0), published)
    }

    @Test
    fun `tolerance boundary coordinates should publish inside the bound`() {
        val program = parseFlatZinc("var float: x :: output_var; constraint float_le(2.0, x); solve minimize x;")
        val boundary = BigFraction.ofLong(2) - BigFraction.of(BIG_ONE, bigIntOf(10_000_000))
        val sample = Sample(BooleanArray(0), LongArray(0), doubleArrayOf(boundary.toDouble()), listOf(boundary))

        val output = writeFlatZincSolution(program, sample, outputObjective = true)
        val printed = output.lineSequence().first { it.startsWith("x = ") }.removePrefix("x = ")
            .removeSuffix(";").toDouble()

        assertTrue(requireNotNull(BigFraction.ofDouble(printed)) >= boundary, output)
        assertTrue(decimalValue(printed) >= boundary, output)
        assertTrue("% objective=$printed" in output.lines(), output)
        assertTrue("% klause-exact: x = $boundary;" in output, output)
    }

    @Test
    fun `coupled boundary coordinates should retain joint feasibility`() {
        val source = """
            var float: x :: output_var; var float: y :: output_var;
            constraint float_le(2.0, x);
            constraint float_le(2.0, y);
            constraint float_lin_eq([1000000000.0, -1000000000.0], [x, y], 0.0);
            solve satisfy;
        """.trimIndent()
        val program = parseFlatZinc(source)
        val boundary = BigFraction.ofLong(2) - BigFraction.of(BIG_ONE, bigIntOf(10_000_000))
        val sample = Sample(BooleanArray(0), LongArray(0), DoubleArray(2) { boundary.toDouble() },
            List(2) { boundary })

        val output = writeFlatZincSolution(program, sample)
        val values = output.lineSequence().filter { it.startsWith("x = ") || it.startsWith("y = ") }
            .map { it.substringAfter(" = ").removeSuffix(";").toDouble() }.toList()

        assertEquals(2, values.size)
        assertEquals(values[0], values[1], output)
        assertTrue(values.all { requireNotNull(BigFraction.ofDouble(it)) >= boundary }, output)
    }

    @Test
    fun `output model bindings should use the checked tolerance coordinates`() {
        val program = parseFlatZinc("var float: x; constraint float_le(2.0, x); solve minimize x;")
        val boundary = BigFraction.ofLong(2) - BigFraction.of(BIG_ONE, bigIntOf(10_000_000))
        val sample = Sample(BooleanArray(0), LongArray(0), doubleArrayOf(boundary.toDouble()), listOf(boundary))

        val output = OznApplier("float: x; output [show(x), \"\\n\"];").render(program, sample)

        val printed = output.lineSequence().first { !it.startsWith('%') }.toDouble()
        assertTrue(requireNotNull(BigFraction.ofDouble(printed)) >= boundary, output)
        assertTrue("% objective=$printed" in output.lines(), output)
    }

    @Test
    fun `unrepresentable tolerance coordinates should withhold the decimal block`() {
        val program = parseFlatZinc("var float: x; constraint float_lin_eq([3.0], [x], 1.0); solve satisfy;",
            semanticOverrides = SemanticOverrides(feasibilityTolerance = SourceTolerance(
                SemanticRational.of(BIG_ONE, bigIntOf(10_000_000_000).let { it * it }))))
        val third = BigFraction.of(BIG_ONE, bigIntOf(3))
        val sample = Sample(BooleanArray(0), LongArray(0), doubleArrayOf(third.toDouble()), listOf(third))

        assertFailsWith<IllegalArgumentException> { writeFlatZincSolution(program, sample) }
    }

    @Test
    fun `irrational source coordinates should retain their selected exact root`() {
        val program = parseFlatZinc("var 0.0..2.0: x :: output_var; solve minimize x;", exactFloats = true)
        val root = AlgebraicArithmetic().roots(RationalPolynomial(
            listOf(BigFraction.ofLong(-2), BigFraction.ZERO, BigFraction.ONE))).last()
        val assignment = OpenTheoryAssignment.ExactNra(ExactNraAssignment(BooleanArray(0), listOf(root)))

        val output = writeFlatZincSolution(program.sourceProgram, assignment, outputObjective = true)

        assertTrue("% klause-exact: x = root(2;[-2,0,1]);" in output.lines(), output)
        assertTrue("% klause-exact: _objective = root(2;[-2,0,1]);" in output.lines(), output)
        assertTrue(output.endsWith("----------\n"), output)
    }

    @Test
    fun `solved algebraic coordinates should print their nearest binary64 value`() {
        for ((square, printed) in listOf("1.0" to 1.0, "2.0" to sqrt(2.0))) {
            val program = parseFlatZinc(
                "var 0.0..3.0: x :: output_var; var 0.0..3.0: y; constraint float_times(x, x, y); " +
                    "constraint float_eq(y, $square); solve satisfy;",
                exactFloats = true,
            )
            val request = program.problem.pipelineRequest()
            val execution = OpenTheoryPipeline.execute(request, engine = FiniteEngine.BACKTRACK)
            val witness = assertIs<OpenTheoryResult.Sat>(execution.result).assignment

            val output = writeFlatZincSolution(program.sourceProgram, witness)

            assertTrue("x = $printed;" in output.lines(), output)
        }
    }

    @Test
    fun `a coordinate past binary64 should print the largest finite value as an overflow`() {
        val program = parseFlatZinc("var float: x :: output_var; solve satisfy;", exactFloats = true)
        fun power(exponent: Int) = BigFraction.ofInteger(BIG_ONE shl exponent)
        val root = AlgebraicReal(RationalPolynomial(listOf(power(2100).negated(), BigFraction.ZERO, BigFraction.ONE)),
            2, RationalInterval(power(1049), power(1051)))
        val rational = power(1100)
        val outputs = listOf(
            "algebraic" to writeFlatZincSolution(program.sourceProgram,
                OpenTheoryAssignment.ExactNra(ExactNraAssignment(BooleanArray(0), listOf(root)))),
            "rational" to writeFlatZincSolution(program.sourceProgram,
                Sample(BooleanArray(0), LongArray(0), doubleArrayOf(rational.toDouble()), listOf(rational))),
        )
        for ((name, output) in outputs) {
            assertTrue("x = ${Double.MAX_VALUE};" in output.lines(), "$name\n$output")
            assertTrue("% klause-float-rounding: x = overflow" in output.lines(), "$name\n$output")
        }
    }

    @Test
    fun `a narrowing out of allowance should print the interval midpoint as undetermined`() {
        val program = parseFlatZinc("var 0.0..2.0: x :: output_var; solve satisfy;", exactFloats = true)
        val root = AlgebraicArithmetic().roots(RationalPolynomial.of(-1, 0, 1)).last()
        val assignment = OpenTheoryAssignment.ExactNra(ExactNraAssignment(BooleanArray(0), listOf(root)))

        val output = writeFlatZincSolution(program.sourceProgram, assignment, false, ExecutionControl { true })

        assertTrue("x = ${root.approximateDouble};" in output.lines(), output)
        assertTrue("% klause-float-rounding: x = undetermined" in output.lines(), output)
    }

    @Test
    fun `certified rational coordinates should accompany standard decimal assignments`() {
        val program = parseFlatZinc("var float: x :: output_var; solve minimize x;", exactFloats = true)
        val third = BigFraction.of(bigIntOf(1), bigIntOf(3))
        val sample = Sample(BooleanArray(0), LongArray(0), doubleArrayOf(third.toDouble()), listOf(third))

        val output = writeFlatZincSolution(program, sample, outputObjective = true)

        assertTrue("x = 0.3333333333333333;\n" in output)
        assertTrue("% klause-exact: x = 1/3;\n" in output)
        assertTrue("% klause-exact: _objective = 1/3;\n" in output)
        assertTrue(output.endsWith("----------\n"))
    }

    @Test
    fun `open witnesses should retain exact rational coordinates`() {
        val program = parseFlatZinc("var float: x; solve satisfy;", exactFloats = true)
        val third = BigFraction.of(bigIntOf(1), bigIntOf(3))
        val assignment = OpenTheoryAssignment.Sampled(
            Sample(BooleanArray(0), LongArray(0), doubleArrayOf(third.toDouble()), listOf(third)),
        )

        val output = writeFlatZincSolution(program, assignment)

        assertTrue("% klause-exact: x = 1/3;\n" in output)
    }

    @Test
    fun `output model rendering should preserve authoritative coordinates`() {
        val program = parseFlatZinc("var float: x; solve minimize x;", exactFloats = true)
        val third = BigFraction.of(bigIntOf(1), bigIntOf(3))
        val sample = Sample(BooleanArray(0), LongArray(0), doubleArrayOf(third.toDouble()), listOf(third))
        val applier = OznApplier("float: x; output [show(x)];")

        val output = applier.render(program, sample)

        assertTrue("% klause-exact: x = 1/3;\n" in output)
        assertTrue("% klause-exact: _objective = 1/3;\n" in output)
        assertTrue(output.endsWith("----------\n"))
    }

    @Test
    fun `approximate samples should not claim exact coordinates`() {
        val program = parseFlatZinc("var float: x; solve satisfy;", exactFloats = true)
        val sample = Sample(BooleanArray(0), LongArray(0), doubleArrayOf(0.3))

        val output = writeFlatZincSolution(program, sample)

        assertTrue("klause-exact" !in output)
    }

    @Test
    fun `solution writer should render custom output items`() {
        val src = """
            var 0..5: a;
            var 0..5: b;
            constraint int_lin_eq([1, 1], [a, b], 3);
            solve satisfy;
            output ["a=", show(a), " b=", show(b), "\n"];
        """.trimIndent()
        val program = parseFlatZinc(src)
        val sample = BacktrackSolver(program.problem.bake()).sample(BacktrackParams(randomSeed = 0L)).assignment!!
        val rendered = writeFlatZincSolution(program, sample)
        assertTrue(rendered.startsWith("a="), "got: $rendered")
        assertTrue(rendered.contains(" b="), "got: $rendered")
        assertTrue(rendered.contains("----------"))
        assertEquals(3, sample.ints[0] + sample.ints[1])
    }

    @Test
    fun `solution writer should reconstruct set output from indicators`() {
        val src = """
            var set of 1..3: s :: output_var;
            constraint set_in(1, s);
            constraint set_in(3, s);
            constraint set_card(s, 2);
            solve satisfy;
        """.trimIndent()
        val program = parseFlatZinc(src)
        val r = program.solve()
        val sat = assertIs<SolveResult.Sat>(r)
        val output = writeFlatZincSolution(program, sat.assignment)
        assertTrue(output.contains("s = {1, 3};"), "got: $output")
    }

    @Test
    fun `numerical nonlinear FlatZinc optimum should repair and publish printable decimals`() {
        val src = """
            var int: x :: output_var;
            var float: f :: output_var;
            var float: t :: output_var;
            var -4.0..4.0: y :: output_var;
            var float: z :: output_var;
            constraint int2float(x, f);
            constraint float_times(f, f, t);
            constraint float_times(y, y, z);
            solve maximize z;
        """.trimIndent()
        val program = parseFlatZinc(src)
        val policy = requireNotNull(program.semantics.effective.feasibilityTolerance)
        val scope = RealToleranceScope.of(program.problem)

        // Direct repair check for the exact boundary point that passes binary64 but misses decimal printing.
        val fId = program.floatVarsByName.getValue("f").varId
        val tId = program.floatVarsByName.getValue("t").varId
        val yId = program.floatVarsByName.getValue("y").varId
        val zId = program.floatVarsByName.getValue("z").varId
        val xId = program.intVarsByName.getValue("x")
        val reals = DoubleArray(program.problem.numRealVars)
        reals[fId] = -62500.00000000629
        reals[tId] = reals[fId] * reals[fId]
        reals[yId] = -4.0
        reals[zId] = 16.0
        val ints = LongArray(program.problem.numIntVars)
        ints[xId] = -62500L
        val boundary = Sample(BooleanArray(program.problem.numBoolVars), ints, reals)
        val repaired = assertNotNull(scope.publishableSample(program.problem, boundary, policy, ExecutionControl.Never))
        assertEquals(-62500.0, repaired.approximateRealValue(fId))
        assertEquals(3_906_250_000.0, repaired.approximateRealValue(tId))
        assertTrue(scope.acceptsPublished(program.problem, repaired, policy, ExecutionControl.Never))

        // Full numerical optimize + FlatZinc decimal rendering must succeed and prove z = 16.
        val maximizeObj = assertNotNull(program.linearObjective()).negated()
        val optimum = execute(
            SourceAttachment(program.problem),
            ExecutionOperation.OPTIMIZE,
            5_000L,
            maximizeObj,
            maximize = true,
        ).optimal()
        assertEquals(BigFraction.ofLong(16), optimum.value)
        val output = writeFlatZincSolution(program, optimum.assignment, outputObjective = true)
        assertTrue(output.contains("z = 16.0;"), output)
        assertTrue(output.endsWith("----------\n"), output)
    }

    @Test
    fun `unprintable FlatZinc coordinate should be rejected by publishableSample`() {
        val program = parseFlatZinc(
            "var float: x; constraint float_lin_eq([3.0], [x], 1.0); solve satisfy;",
            semanticOverrides = SemanticOverrides(
                feasibilityTolerance = SourceTolerance(
                    SemanticRational.of(BIG_ONE, bigIntOf(10_000_000_000).let { it * it }),
                ),
            ),
        )
        val policy = requireNotNull(program.semantics.effective.feasibilityTolerance)
        val scope = RealToleranceScope.of(program.problem)
        val third = BigFraction.of(BIG_ONE, bigIntOf(3))
        val sample = Sample(BooleanArray(0), LongArray(0), doubleArrayOf(third.toDouble()))

        assertNull(scope.publishableSample(program.problem, sample, policy, ExecutionControl.Never))
    }
}
