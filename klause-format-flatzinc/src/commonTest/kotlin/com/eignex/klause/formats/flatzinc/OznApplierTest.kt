package com.eignex.klause.formats.flatzinc

import com.eignex.klause.formats.minizinc.OznParseException
import com.eignex.klause.solution.Sample
import com.eignex.klause.util.Cancellation
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import com.eignex.util.numbers.parseBigInt
import kotlin.coroutines.cancellation.CancellationException
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertTrue

class OznApplierTest {
    @Test
    fun `finite set bindings should widen elements at the output boundary`() {
        val program = parseFlatZinc("var set of {-2147483648,2147483647}: s; solve satisfy;")
        val sample = Sample(BooleanArray(program.problem.numBoolVars) { true }, LongArray(0))
        val applier = OznApplier("set of int: s; output [show(s)];")

        val out = applier.render(program, sample)

        assertEquals("{-2147483648, 2147483647}\n----------\n", out)
    }

    @Test
    fun `set parameter arrays should preserve signed elements in output`() {
        val program = parseFlatZinc(
            "array[1..2] of set of int: a = [{-2147483648},{2147483647}]; solve satisfy;",
        )
        val sample = Sample(BooleanArray(0), LongArray(0))
        val applier = OznApplier("array[1..2] of set of int: a; output [show(a)];")

        val out = applier.render(program, sample)

        assertTrue("[{-2147483648}, {2147483647}]" in out, out)
    }

    @Test
    fun `integer bindings outside the rendering range should report an evaluation error`() {
        val program = parseFlatZinc("var int: x; solve satisfy;")
        val sample = Sample(BooleanArray(0), LongArray(0), exactInts = listOf(parseBigInt("9223372036854775808")))
        val applier = OznApplier("int: x; output [show(x)];")

        assertFailsWith<OznParseException> { applier.render(program, sample) }
    }

    @Test
    fun `wide interval set parameter arrays should not fail or expand during ozn rendering`() {
        val program = parseFlatZinc(
            """
            array [1..1] of set of int: labels = [-2147483648..2147483647];
            var 0..0: x;
            constraint fzn_mdd([x], 1, [1], 1, [1], labels, [0]);
            solve satisfy;
            """.trimIndent(),
        )
        val sample = Sample(BooleanArray(0), longArrayOf(0L))

        val unusedOut = OznApplier("""int: x; output ["x = ", show(x), ";\n"];""").render(program, sample)
        assertEquals("x = 0;\n----------\n", unusedOut)

        val usedOut = OznApplier("array[1..1] of set of int: labels; output [show(labels)];").render(program, sample)
        assertEquals("[-2147483648..2147483647]\n----------\n", usedOut)
    }

    @Test
    fun `ozn applier should forward caller cancellation to output rendering`() {
        val program = parseFlatZinc("var 0..0: x; solve satisfy;")
        val sample = Sample(BooleanArray(0), longArrayOf(0L))
        val applier = OznApplier("int: x; output [show([i | i in 1..1000001])];")
        var work = 0L
        val tight = ExecutionControl(Cancellation { work >= 1_000L }, WorkMeter { work += it })

        assertFailsWith<CancellationException> { applier.render(program, sample, cancellation = tight) }
    }
}
