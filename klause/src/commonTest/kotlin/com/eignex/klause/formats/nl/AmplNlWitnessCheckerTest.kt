package com.eignex.klause.formats.nl

import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.pipeline.ExecutionOperation
import com.eignex.klause.solver.pipeline.FiniteEngine
import com.eignex.klause.solver.pipeline.SourceAttachment
import com.eignex.klause.solver.pipeline.SourceSetup
import com.eignex.klause.solver.pipeline.SourceSetupRequest
import com.eignex.klause.solver.pipeline.check
import com.eignex.klause.solver.validation.LinearSourceCheck
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull

class AmplNlWitnessCheckerTest {
    @Test
    fun `a binary witness must respect the implicit range even with free written bounds`() {
        val source = """
            g3 1 1 0
             1 0 0 0 0
             0 0
             0 0
             0 0 0
             0 0 0 1
             1 0 0 0 0
             0 0
             0 0
             0 0 0 0 0
            b
            3
        """.trimIndent()

        val result = AmplNl.checkWitness(source, doubleArrayOf(2.0))

        assertEquals(1.0, assertIs<AmplNlWitnessCheck.Rejected>(result).maxViolation)
    }

    @Test
    fun `a binary witness can activate its implicit lower bound in a complementarity row`() {
        val source = """
            g3 1 1 0
             1 1 0 0 0
             0 0 1 0
             0 0
             0 0 0
             0 0 0 1
             1 0 0 0 0
             0 0
             0 0
             0 0 0 0 0
            C0
            n1
            r
            5 3 1
            b
            3
        """.trimIndent()

        val result = AmplNl.checkWitness(source, doubleArrayOf(0.0))

        assertIs<AmplNlWitnessCheck.Accepted>(result)
    }

    @Test
    fun `a free row imposes no domain restriction on its witness`() {
        val source = """
            g3 1 1 0
             1 1 0 0 0
             1 0
             0 0
             1 0 0
             0 0 0 1
             0 0 0 0 0
             0 0
             0 0
             0 0 0 0 0
            C0
            o43
            v0
            r
            3
            b
            4 -1
        """.trimIndent()

        val result = AmplNl.checkWitness(source, doubleArrayOf(-1.0))

        assertIs<AmplNlWitnessCheck.Accepted>(result)
    }

    @Test
    fun `an undefined common expression used only by a free row permits the witness`() {
        val source = """
            g3 1 1 0
             1 1 0 0 0
             1 0
             0 0
             1 0 0
             0 0 0 1
             0 0 0 0 0
             0 0
             0 0
             0 0 0 1 0
            V1 0 1
            o43
            v0
            C0
            v1
            r
            3
            b
            4 -1
        """.trimIndent()

        val result = AmplNl.checkWitness(source, doubleArrayOf(-1.0))

        assertIs<AmplNlWitnessCheck.Accepted>(result)
    }

    @Test
    fun `the objective still requires a common expression shared with a free row`() {
        val source = """
            g3 1 1 0
             1 1 1 0 0
             1 1
             0 0
             1 1 1
             0 0 0 1
             0 0 0 0 0
             0 0
             0 0
             1 0 0 0 0
            V1 0 0
            o43
            v0
            C0
            v1
            O0 0
            v1
            r
            3
            b
            4 -1
        """.trimIndent()

        val result = AmplNl.checkWitness(source, doubleArrayOf(-1.0))

        assertIs<AmplNlWitnessCheck.Rejected>(result)
    }

    @Test
    fun `text column counts in either case and an advisory suffix should leave the witness unchanged`() {
        for (tag in listOf("k", "K")) {
            val source = """
                g3 1 1 0
                 2 1 0 0 0
                 0 0
                 0 0
                 0 0 0
                 0 0 0 1
                 0 0 0 0 0
                 2 0
                 0 0
                 0 0 0 0 0
                S0 1 priority
                0 7
                C0
                s1
                r
                4 6
                b
                3
                3
                ${tag}1
                1
                J0 2
                0 1
                1 1
            """.trimIndent()

            assertIs<AmplNlWitnessCheck.Accepted>(AmplNl.checkWitness(source, doubleArrayOf(2.0, 3.0)), tag)
            assertIs<AmplNlWitnessCheck.Rejected>(AmplNl.checkWitness(source, doubleArrayOf(2.0, 2.0)), tag)
        }
    }

    @Test
    fun `binary column counts and an advisory suffix should leave the witness unchanged`() {
        val header = """
            b3 1 1 0
             1 1 0 0 0
             0 0
             0 0
             0 0 0
             0 0 1 1
             0 0 0 0 0
             1 0
             0 0
             0 0 0 0 0
        """.trimIndent().encodeToByteArray() + 10.toByte()
        val suffix = "53" + "00000000" + "01000000" + "08000000" + "7072696f72697479" + "00000000" + "07000000"
        val body = "4300000000" + "730100"
        val bounds = "72" + "34" + "0000000000000840" + "62" + "33"
        for (tag in listOf("6b", "4b")) {
            val jacobian = tag + "00000000" + "4a00000000" + "01000000" + "00000000" + "000000000000f03f"
            val source = header + (suffix + body + bounds + jacobian).hexToByteArray()

            assertIs<AmplNlWitnessCheck.Accepted>(AmplNl.checkWitness(source, doubleArrayOf(2.0)), tag)
            assertIs<AmplNlWitnessCheck.Rejected>(AmplNl.checkWitness(source, doubleArrayOf(3.0)), tag)
        }
    }

    @Test
    fun `a suffix the reader refuses should leave the witness undecided`() {
        val source = """
            g3 1 1 0
             1 0 0 0 0
             0 0
             0 0
             0 0 0
             0 0 0 1
             0 0 0 0 0
             0 0
             0 0
             0 0 0 0 0
            S0 1 sosno
            0 1
            b
            3
        """.trimIndent()

        assertIs<AmplNlWitnessCheck.Unsupported>(AmplNl.checkWitness(source, doubleArrayOf(2.0)))
    }

    @Test
    fun `a declared bound should admit only the larger tolerance at its own magnitude`() {
        val source = singleVariable(discrete = "0 0 0 0 0", bound = "1 100")

        assertIs<AmplNlWitnessCheck.Accepted>(AmplNl.checkWitness(source, doubleArrayOf(101.0), 1.0, 0.01))
        assertIs<AmplNlWitnessCheck.Rejected>(AmplNl.checkWitness(source, doubleArrayOf(101.0078125), 1.0, 0.01))
    }

    @Test
    fun `an integer coordinate within the absolute tolerance of an integer should be rejected`() {
        val source = singleVariable(discrete = "0 1 0 0 0", bound = "0 0 10")

        val result = AmplNl.checkWitness(source, doubleArrayOf(3.0 + 1e-9), 1e-6)

        assertIs<AmplNlWitnessCheck.Rejected>(result)
    }

    @Test
    fun `a row should admit only the larger of its two tolerances`() {
        val source = twoVariableRow(body = "n0", row = "1 100", linear = listOf("1", "1"))

        assertIs<AmplNlWitnessCheck.Accepted>(AmplNl.checkWitness(source, doubleArrayOf(101.0, 0.0), 1.0, 0.01))
        assertIs<AmplNlWitnessCheck.Rejected>(AmplNl.checkWitness(source, doubleArrayOf(101.5, 0.0), 1.0, 0.01))
    }

    @Test
    fun `the relative tolerance of a row should count cancelling activities and skip its constant`() {
        val cancelling = twoVariableRow(body = "o2\nv0\nv0", row = "4 0", linear = listOf("0", "-1"))
        val shifted = twoVariableRow(body = "n1000000", row = "1 1000000", linear = listOf("1", "0"))

        val counted = AmplNl.checkWitness(cancelling, doubleArrayOf(10.0, 100.125), 0.0, 0.001)
        val skipped = AmplNl.checkWitness(shifted, doubleArrayOf(1.0, 0.0), 0.0, 0.001)

        assertIs<AmplNlWitnessCheck.Accepted>(counted)
        assertIs<AmplNlWitnessCheck.Rejected>(skipped)
    }

    @Test
    fun `the absolute tolerance of a row should follow its equilibrated scale`() {
        val large = twoVariableRow(body = "n0", row = "1 1000000", linear = listOf("1000000", "0"))
        val small = twoVariableRow(body = "n0", row = "1 0.000001", linear = listOf("0.000001", "0"))

        assertIs<AmplNlWitnessCheck.Accepted>(AmplNl.checkWitness(large, doubleArrayOf(1.0 + 1e-8, 0.0)))
        assertIs<AmplNlWitnessCheck.Rejected>(AmplNl.checkWitness(small, doubleArrayOf(1.05, 0.0)))
    }

    @Test
    fun `an active complementary bound should admit its relative tolerance`() {
        val source = twoVariableRow(body = "n1", row = "5 1 1", linear = listOf("0", "0"), bound = "2 1000")

        val result = AmplNl.checkWitness(source, doubleArrayOf(1000.5, 0.0), 0.0, 0.001)

        assertIs<AmplNlWitnessCheck.Accepted>(result)
    }

    @Test
    fun `a nonlinear row should be judged as its captured source judges it`() {
        val source = twoVariableRow(
            body = "o0\no2\nn1000000\no5\nv0\nn2\no64\n2\nn1\nn1\nn3\nv1", row = "1 1000000", linear = listOf("3", "0"),
        )
        val prepared = assertNotNull(SourceSetup.prepare(SourceSetupRequest(
            SourceAttachment(AmplNl.parse(source), ProblemSettings()), ExecutionOperation.SATISFY,
            FiniteEngine.BACKTRACK,
        )).linearSource)
        for ((offset, admitted) in listOf(0.0625 to true, 0.25 to false)) {
            val point = doubleArrayOf(1.0, -3.0 + offset)

            val captured = prepared.check(Sample(booleanArrayOf(), longArrayOf(), point), ExecutionControl.Never)
            val direct = AmplNl.checkWitness(source, point)

            assertEquals(admitted, captured is LinearSourceCheck.Accepted)
            assertEquals(admitted, direct is AmplNlWitnessCheck.Accepted)
        }
    }

    private fun singleVariable(discrete: String, bound: String): String = """
        g3 1 1 0
         1 0 0 0 0
         0 0
         0 0
         0 0 0
         0 0 0 1
         $discrete
         0 0
         0 0
         0 0 0 0 0
        b
        $bound
    """.trimIndent()

    private fun twoVariableRow(body: String, row: String, linear: List<String>, bound: String = "3"): String = """
        g3 1 1 0
         2 1 0 0 0
         1 0
         0 0
         2 0 0
         0 0 0 1
         0 0 0 0 0
         2 0
         0 0
         0 0 0 0 0
    """.trimIndent() + "\nC0\n$body\nr\n$row\nb\n$bound\n3\nk1\n1\nJ0 2\n0 ${linear[0]}\n1 ${linear[1]}"
}
