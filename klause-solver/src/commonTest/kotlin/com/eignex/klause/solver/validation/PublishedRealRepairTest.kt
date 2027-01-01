package com.eignex.klause.solver.validation

import com.eignex.klause.formats.flatzinc.parseFlatZinc
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.solution.Sample
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.times
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class PublishedRealRepairTest {
    @Test
    fun `boundary int2float product witness should repair to printable decimals`() {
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
