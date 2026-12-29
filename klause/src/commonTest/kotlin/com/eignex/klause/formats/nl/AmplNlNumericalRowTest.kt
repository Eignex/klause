package com.eignex.klause.formats.nl

import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.ir.SemanticRational.Companion.ofLong
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.solver.source.PreparedLinearSource
import com.eignex.klause.solver.validation.LinearSourceCheck
import com.eignex.klause.util.Cancellation
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import kotlin.math.exp
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs

class AmplNlNumericalRowTest {
    @Test
    fun `a numerical count should use exact truth at the comparison boundary`() {
        val source = prepareExpression("o59\n1\no29\nv0\nn1", "4 0", "0 0 2")

        assertIs<LinearSourceCheck.Accepted>(source.checkAt(1.0))
        assertEquals(LinearSourceCheck.Rejected, source.checkAt(1.00000001))
    }

    @Test
    fun `a numerical numberof should preserve repeated operands`() {
        val source = prepareExpression("o60\n3\nn1\nv0\nv0", "4 2", "0 0 2")

        assertIs<LinearSourceCheck.Accepted>(source.checkAt(1.0))
    }

    @Test
    fun `a numerical conditional should use only the selected branch value`() {
        val source = prepareExpression("o35\no29\nv0\nn0\nn7\nn11", "4 11", "0 -2 2")

        assertIs<LinearSourceCheck.Accepted>(source.checkAt(-1.0))
        assertEquals(LinearSourceCheck.Rejected, source.checkAt(1.0))
    }

    @Test
    fun `a numerical conditional should permit a zero divisor in an inactive nested branch`() {
        val source = prepareExpression("o35\no29\nv0\nn0\no35\no28\nv0\nn0\no3\nn6\nv0\nn5\nn7", "4 7", "0 -2 2")

        assertIs<LinearSourceCheck.Accepted>(source.checkAt(0.0))
    }

    @Test
    fun `a numerical conditional should reject a zero divisor in the selected branch`() {
        val source = prepareExpression("o35\no28\nv0\nn0\no3\nn0\nv0\nn0", "4 0", "0 -2 2")

        assertEquals(LinearSourceCheck.Rejected, source.checkAt(0.0))
    }

    @Test
    fun `a numerical disjunction should skip an undefined quotient after a true quotient comparison`() {
        val first = "o24\nv0\nn0"
        val second = "o24\no3\nn6\nv0\nn3"
        val last = "o29\no3\nn1\no1\nv0\nn2\nn0"
        val source = prepareNumericalSource(AmplNl.parse(logicalModel("o71\n3\n$first\n$second\n$last")))

        assertIs<LinearSourceCheck.Accepted>(source.checkAt(2.0))
    }

    @Test
    fun `a numerical logical row should compare real operands without feasibility slack`() {
        val source = prepareNumericalSource(AmplNl.parse(
            logicalModel("o20\no29\nv0\nn0\no24\nv0\nn-1"),
            SemanticOverrides(feasibilityTolerance = SourceTolerance(absolute = ofLong(1))),
        ))

        assertEquals(LinearSourceCheck.Rejected, source.checkAt(-0.03125))
        assertIs<LinearSourceCheck.Accepted>(source.checkAt(0.03125))
    }

    @Test
    fun `a numerical logical row should reject an unsupported analytic domain`() {
        val model = AmplNl.parse(logicalModel("o22\no5\nn-2\nv0\nn0"))
        assertFailsWith<AmplNlFormatException> {
            model.prepare(ProblemSettings())
        }
    }

    @Test
    fun `a numerical complementarity row should qualify the body against its active bound`() {
        val source = prepareNumericalSource(AmplNl.parse(
            nlHeaderRows("2 1 0 0 0", nonlinear = "0 0 1 0 0 0", nonzeros = "1 0") + """
            C0
            n1
            r
            5 3 1
            b
            0 0 2
            3
            k1
            0
            J0 1
            1 1
            """.trimIndent(),
        ))
        val points = listOf(
            Triple(0.0, 1.0, true), Triple(0.0, -2.0, false),
            Triple(1.0, -1.0, true), Triple(1.0, 1.0, false),
            Triple(2.0, -2.0, true), Triple(2.0, 1.0, false),
        )

        for ((variable, argument, feasible) in points) {
            val witness = source.checkAt(variable, argument)

            if (feasible) assertIs<LinearSourceCheck.Accepted>(witness)
            else assertEquals(LinearSourceCheck.Rejected, witness)
        }
    }

    @Test
    fun `a numerical quotient should resolve its nested divisor`() {
        val source = prepareExpression("o3\nn6\no3\nn2\nv0", row = "4 -9", bound = "4 -3")

        assertIs<LinearSourceCheck.Accepted>(source.checkAt(-3.0))
    }

    @Test
    fun `an evaluated zero product should require its quotient to be defined`() {
        for (divisor in listOf("v0", "n0")) {
            val source = prepareExpression("o2\nn0\no3\nn6\n$divisor", row = "4 0", bound = "4 0")

            assertEquals(LinearSourceCheck.Rejected, source.checkAt(0.0))
        }
    }

    @Test
    fun `a zero divisor should not admit an unsupported sibling domain`() {
        assertFailsWith<AmplNlFormatException> {
            prepareExpression("o0\no3\nn6\nn0\no5\nn-2\nv0", row = "4 0", bound = "4 0")
        }
    }

    @Test
    fun `a numerical inverse hyperbolic cosine should evaluate a variable`() {
        val source = prepareExpression("o52\nv0", row = "4 0.6931471805599453", bound = "4 1.25")

        assertIs<LinearSourceCheck.Accepted>(source.checkAt(1.25))
    }

    @Test
    fun `an inactive inverse hyperbolic operation should allow an invalid argument`() {
        for (undefined in listOf("o47\nn1", "o52\nn0.99999999")) {
            val source = prepareExpression("o35\no29\nv0\nn1\n$undefined\nn7", row = "4 7", bound = "4 0")

            assertIs<LinearSourceCheck.Accepted>(source.checkAt(0.0))
        }
    }

    @Test
    fun `a numerical root row should validate nested irrational values`() {
        val source = prepareExpression("o39\no39\nv0", row = "4 1.189207115002721", bound = "4 2")

        assertIs<LinearSourceCheck.Accepted>(source.checkAt(2.0))
    }

    @Test
    fun `a numerical logical row should hold at its decimal boundary`() {
        val comparison = """
            o23
            o2
            n0.1
            v0
            n0.1
        """.trimIndent()
        val source = prepareNumericalSource(AmplNl.parse(logicalModel(comparison)))

        assertIs<LinearSourceCheck.Accepted>(source.checkAt(1.0))
    }

    @Test
    fun `a numerical root row should accept a decimal radicand of zero`() {
        val root = """
            o39
            o1
            o2
            n0.1
            v0
            n0.1
        """.trimIndent()
        val source = prepareExpression(root, "4 0", "0 1 2")

        assertIs<LinearSourceCheck.Accepted>(source.checkAt(1.0))
    }

    @Test
    fun `a numerical exponential row should accept its nearest binary64 value`() {
        val source = prepareExpression("o44\nv0", "4 ${exp(16.0)}", "4 16")

        assertIs<LinearSourceCheck.Accepted>(source.checkAt(16.0))
    }

    @Test
    fun `a numerical root row should read a radicand lost to cancellation as zero`() {
        for (subtrahend in listOf("1.4456468917292499e-16", "1.4456468917292502e-16")) {
            val root = """
                o39
                o1
                o1
                o44
                v0
                n2.718281828459045
                n$subtrahend
            """.trimIndent()
            val source = prepareExpression(root, "4 0", "4 1")

            assertIs<LinearSourceCheck.Accepted>(source.checkAt(1.0), subtrahend)
        }
    }

    @Test
    fun `a strict numerical comparison should read a difference lost to cancellation as zero`() {
        val difference = "o1\no1\no1\no44\nv0\nn2.718281828459045\nn1.4456468917292499e-16\nn2.2524186180118440e-32"
        val source = prepareNumericalSource(AmplNl.parse(logicalModel("o29\n$difference\nn0", bound = "4 1")))

        assertEquals(LinearSourceCheck.Rejected, source.checkAt(1.0))
    }

    @Test
    fun `a numerical root row should decline when its check exhausts the work allowance`() {
        val radicand = "o1\no1\no44\nv0\nn2.718281828459045\nn1.4456468917292499e-16"
        val source = prepareExpression("o39\n$radicand", "4 0", "4 1")
        var work = 0L
        val stop = ExecutionControl(Cancellation { work >= 10 }, WorkMeter { work += it })

        assertEquals(LinearSourceCheck.Declined, source.checkAt(1.0, stop = stop))
    }

    @Test
    fun `a numerical expression should use the values of its nested extrema`() {
        val source = prepareExpression("o6\no12\n2\nn-5\no15\nv0\no11\n2\nv0\nn3", row = "4 4", bound = "4 -2")

        assertIs<LinearSourceCheck.Accepted>(source.checkAt(-2.0))
    }

    @Test
    fun `a numerical extremum should require an operand quotient to be defined`() {
        val source = prepareExpression("o11\n2\nn0\no3\nn6\nv0", row = "4 0", bound = "4 0")

        assertEquals(LinearSourceCheck.Rejected, source.checkAt(0.0))
    }

    @Test
    fun `a numerical piecewise term should preserve the zero anchor across a negative breakpoint`() {
        val source = prepareExpression("o64\n2\ns1\nn-1\ns3\nv0", row = "4 -4", bound = "4 -2")

        assertIs<LinearSourceCheck.Accepted>(source.checkAt(-2.0))
    }

    private fun prepareExpression(body: String, row: String, bound: String): PreparedLinearSource =
        prepareNumericalSource(AmplNl.parse(singleRowModel(body, row, bound)))
}
