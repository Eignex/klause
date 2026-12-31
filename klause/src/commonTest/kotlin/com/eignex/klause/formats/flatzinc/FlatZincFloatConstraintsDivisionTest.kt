package com.eignex.klause.formats.flatzinc

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.ir.VarRemap
import com.eignex.klause.result.SolveResult
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.incumbent.Verification
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.pipeline.solveSample
import com.eignex.klause.solver.pipeline.source
import com.eignex.klause.solver.result.QuadraticOptimizationResult
import com.eignex.klause.solver.validation.RealToleranceScope
import com.eignex.klause.solver.validation.acceptsPublished
import com.eignex.klause.solver.validation.publishableSample
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.bigIntOf
import kotlin.math.abs
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotEquals
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class FlatZincFloatConstraintsDivisionTest {
    @Test
    fun `minimizing a float division with a tiny divisor should keep quotient accuracy`() {
        val program = parseFlatZinc(
            """
            var -5.0..5.0: x :: output_var;
            var -20.0..20.0: t :: output_var;
            constraint float_div(x, x, t);
            solve minimize t;
            """.trimIndent(),
        )
        val xId = program.floatVarsByName.getValue("x").varId
        val tId = program.floatVarsByName.getValue("t").varId
        val coefficients = DoubleArray(program.problem.numRealVars).also { it[tId] = 1.0 }

        val execution = BacktrackSolver.source(program.problem)
            .optimize(LinearObjective(realCoefficients = coefficients), BacktrackParams(randomSeed = 0L))

        val optimum = assertIs<QuadraticOptimizationResult.Optimal>(execution.result)
        val x = optimum.incumbent.sample.approximateRealValue(xId)
        val t = optimum.incumbent.sample.approximateRealValue(tId)
        assertTrue(x != 0.0, "divisor x must be nonzero, got $x")
        assertEquals(1.0, t, 1e-6)
    }

    @Test
    fun `float division with a tiny constant divisor should keep quotient accuracy`() {
        val program = parseFlatZinc(
            """
            var 1e-6..1e-6: a;
            var -20.0..20.0: t :: output_var;
            constraint float_div(a, 1e-6, t);
            solve minimize t;
            """.trimIndent(),
        )
        val tId = program.floatVarsByName.getValue("t").varId
        val coefficients = DoubleArray(program.problem.numRealVars).also { it[tId] = 1.0 }

        val execution = BacktrackSolver.source(program.problem)
            .optimize(LinearObjective(realCoefficients = coefficients), BacktrackParams(randomSeed = 0L))

        val optimum = assertIs<QuadraticOptimizationResult.Optimal>(execution.result)
        assertEquals(1.0, optimum.incumbent.sample.approximateRealValue(tId), 1e-6)
    }

    @Test
    fun `float division with an inaccurate constant quotient should be unsatisfiable`() {
        val program = parseFlatZinc(
            """
            var -5.0..5.0: x;
            constraint float_div(x, x, 0.889);
            solve satisfy;
            """.trimIndent(),
        )

        val result = BacktrackSolver.source(program.problem).solveSample(BacktrackParams(randomSeed = 0L))

        assertIs<SolveResult.Unsat>(result)
    }

    @Test
    fun `float division tolerance check should scale by divisor up to one while float times stays unscaled`() {
        val divProgram = parseFlatZinc(
            """
            var -5.0..5.0: x;
            var -20.0..20.0: t;
            constraint float_div(x, x, t);
            solve satisfy;
            """.trimIndent(),
        )
        val divPolicy = requireNotNull(divProgram.semantics.effective.feasibilityTolerance)
        val divScope = RealToleranceScope.of(divProgram.problem)
        val divX = divProgram.floatVarsByName.getValue("x").varId
        val divT = divProgram.floatVarsByName.getValue("t").varId
        fun divSample(x: Double, t: Double): Sample {
            val reals = DoubleArray(divProgram.problem.numRealVars)
            reals[divX] = x
            reals[divT] = t
            return Sample(BooleanArray(divProgram.problem.numBoolVars), LongArray(divProgram.problem.numIntVars), reals)
        }

        val divCases = listOf(
            Triple(-9e-7, 0.889, false),
            Triple(1e-6, 1.0 + 2e-7, false),
            Triple(-9e-7, 1.0, true),
            Triple(1e-6, 1.0 + 5e-8, true),
            Triple(2.0, 1.0 + 4e-8, true),
            Triple(2.0, 1.0 + 8e-8, false),
        )
        for ((x, t, accepted) in divCases) {
            val verdict = divScope.verify(
                divProgram.problem, divSample(x, t), divPolicy, ExecutionControl.Never, integerRows = false,
            )
            if (accepted) {
                assertIs<Verification.Accepted<*, *>>(verdict, "expected accept for x=$x t=$t")
            } else {
                assertIs<Verification.Rejected>(verdict, "expected reject for x=$x t=$t")
            }
        }

        val timesProgram = parseFlatZinc(
            """
            var -5.0..5.0: x;
            var -20.0..20.0: t;
            constraint float_times(x, t, x);
            solve satisfy;
            """.trimIndent(),
        )
        val timesPolicy = requireNotNull(timesProgram.semantics.effective.feasibilityTolerance)
        val timesScope = RealToleranceScope.of(timesProgram.problem)
        val timesReals = DoubleArray(timesProgram.problem.numRealVars)
        timesReals[timesProgram.floatVarsByName.getValue("x").varId] = -9e-7
        timesReals[timesProgram.floatVarsByName.getValue("t").varId] = 0.889
        val timesSample = Sample(
            BooleanArray(timesProgram.problem.numBoolVars),
            LongArray(timesProgram.problem.numIntVars),
            timesReals,
        )
        assertIs<Verification.Accepted<*, *>>(
            timesScope.verify(timesProgram.problem, timesSample, timesPolicy, ExecutionControl.Never, false),
        )
    }

    @Test
    fun `float division with relative tolerance should admit relative quotient error for tiny divisors`() {
        val overrides = SemanticOverrides(
            feasibilityTolerance = SourceTolerance(
                absolute = SemanticRational.of(BIG_ONE, bigIntOf(10_000_000L)),
                relative = SemanticRational.of(BIG_ONE, bigIntOf(10_000L)),
            ),
        )
        val program = parseFlatZinc(
            """
            var -1.0..1.0: a;
            var -1.0..1.0: b;
            var -2000.0..2000.0: t;
            constraint float_div(a, b, t);
            solve satisfy;
            """.trimIndent(),
            semanticOverrides = overrides,
        )
        val policy = requireNotNull(program.semantics.effective.feasibilityTolerance)
        val scope = RealToleranceScope.of(program.problem)
        val aId = program.floatVarsByName.getValue("a").varId
        val bId = program.floatVarsByName.getValue("b").varId
        val tId = program.floatVarsByName.getValue("t").varId
        fun sample(a: Double, b: Double, t: Double): Sample {
            val reals = DoubleArray(program.problem.numRealVars)
            reals[aId] = a
            reals[bId] = b
            reals[tId] = t
            return Sample(BooleanArray(program.problem.numBoolVars), LongArray(program.problem.numIntVars), reals)
        }

        assertIs<Verification.Accepted<*, *>>(
            scope.verify(program.problem, sample(1e-3, 1e-6, 1000.05), policy, ExecutionControl.Never, false),
        )
        assertIs<Verification.Rejected>(
            scope.verify(program.problem, sample(1e-3, 1e-6, 1000.5), policy, ExecutionControl.Never, false),
        )
    }

    @Test
    fun `publishableSample should repair a division quotient rather than its numerator`() {
        val program = parseFlatZinc(
            """
            var -5.0..5.0: x :: output_var;
            var -20.0..20.0: t :: output_var;
            constraint float_div(x, x, t);
            solve minimize t;
            """.trimIndent(),
        )
        val policy = requireNotNull(program.semantics.effective.feasibilityTolerance)
        val scope = RealToleranceScope.of(program.problem)
        val xId = program.floatVarsByName.getValue("x").varId
        val tId = program.floatVarsByName.getValue("t").varId
        val reals = DoubleArray(program.problem.numRealVars)
        reals[xId] = -9e-7
        reals[tId] = 0.889
        val sample = Sample(BooleanArray(program.problem.numBoolVars), LongArray(program.problem.numIntVars), reals)

        val repaired = assertNotNull(scope.publishableSample(program.problem, sample, policy, ExecutionControl.Never))

        assertEquals(-9e-7, repaired.approximateRealValue(xId))
        assertTrue(abs(repaired.approximateRealValue(tId) - 1.0) <= 1e-12)
        assertTrue(scope.acceptsPublished(program.problem, repaired, policy, ExecutionControl.Never))
    }

    @Test
    fun `quotient product structural key and remap should distinguish divisor order and flag`() {
        val product = Product.real(0, 1, 2)
        val quotient = Product.realQuotient(0, 1, 2)
        val swapped = Product.realQuotient(1, 0, 2)

        assertNotEquals(product.structuralKey(), quotient.structuralKey())
        assertNotEquals(quotient.structuralKey(), swapped.structuralKey())

        val remapped = assertIs<Product>(
            quotient.remap(VarRemap(IntArray(0), IntArray(0), intArrayOf(2, 0, 1))),
        )
        assertTrue(remapped.quotientTolerance)
        assertEquals(2, remapped.a)
        assertEquals(0, remapped.b)
        assertEquals(1, remapped.result)
    }
}
