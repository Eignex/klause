package com.eignex.klause.formats.flatzinc

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.ir.VarRemap
import com.eignex.klause.result.SolveResult
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.execution.SourceAnswer
import com.eignex.klause.solver.incumbent.Verification
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.open.OpenTheoryAssignment
import com.eignex.klause.solver.pipeline.optimizeSource
import com.eignex.klause.solver.pipeline.solveSourceSample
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

        val execution = program.problem
            .optimizeSource(LinearObjective(realCoefficients = coefficients), BacktrackParams(randomSeed = 0L))

        val optimum = assertIs<SourceAnswer.Optimal>(execution.answer)
        val sample = assertIs<OpenTheoryAssignment.Sampled>(optimum.point).sample
        val x = sample.approximateRealValue(xId)
        val t = sample.approximateRealValue(tId)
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

        val execution = program.problem
            .optimizeSource(LinearObjective(realCoefficients = coefficients), BacktrackParams(randomSeed = 0L))

        val optimum = assertIs<SourceAnswer.Optimal>(execution.answer)
        val sample = assertIs<OpenTheoryAssignment.Sampled>(optimum.point).sample
        assertEquals(1.0, sample.approximateRealValue(tId), 1e-6)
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

        val result = program.problem.solveSourceSample(BacktrackParams(randomSeed = 0L))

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

        val divCases = listOf(
            Triple(-9.1e-7, 0.9, false),
            Triple(1e-6, 1.0 + 2e-7, false),
            Triple(-9.1e-7, 1.0, true),
            Triple(1e-6, 1.0 + 5e-8, true),
            Triple(2.0, 1.0 + 4e-8, true),
            Triple(2.0, 1.0 + 8e-8, false),
        )
        for ((x, t, accepted) in divCases) {
            val verdict = divScope.verify(
                divProgram.problem,
                divProgram.sampleWithIndicators("x" to x, "t" to t),
                divPolicy,
                ExecutionControl.Never,
                integerRows = false,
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
        val timesSample = timesProgram.sampleWithIndicators("x" to -9.1e-7, "t" to 0.9)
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

        assertIs<Verification.Accepted<*, *>>(
            scope.verify(
                program.problem,
                program.sampleWithIndicators("a" to 1e-3, "b" to 1e-6, "t" to 1000.05),
                policy,
                ExecutionControl.Never,
                false,
            ),
        )
        assertIs<Verification.Rejected>(
            scope.verify(
                program.problem,
                program.sampleWithIndicators("a" to 1e-3, "b" to 1e-6, "t" to 1000.5),
                policy,
                ExecutionControl.Never,
                false,
            ),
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
        val sample = program.sampleWithIndicators("x" to -9.1e-7, "t" to 0.9)

        val repaired = assertNotNull(scope.publishableSample(program.problem, sample, policy, ExecutionControl.Never))

        assertEquals(-9.1e-7, repaired.approximateRealValue(xId))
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

    private fun FlatZincProgram.sampleWithIndicators(vararg values: Pair<String, Double>): Sample {
        val reals = DoubleArray(problem.numRealVars)
        for ((name, value) in values) reals[floatVarsByName.getValue(name).varId] = value
        val bools = BooleanArray(problem.numBoolVars)
        for (factor in problem.factors) {
            if (factor is Linear && factor.isEquivalent && factor.realVars.size == 1) {
                val constants = requireNotNull(factor.realConstants)
                val lhs = constants.realCoefficients.at(0) * reals[factor.realVars[0]]
                val rhs = constants.bound
                bools[factor.activatorBoolVar] = when (factor.op) {
                    LinearOp.LE -> if (factor.strict) lhs < rhs else lhs <= rhs
                    LinearOp.GE -> if (factor.strict) lhs > rhs else lhs >= rhs
                    LinearOp.EQ -> lhs == rhs
                    LinearOp.NE -> lhs != rhs
                }
            }
        }
        return Sample(bools, LongArray(problem.numIntVars), reals)
    }
}
