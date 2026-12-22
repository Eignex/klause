package com.eignex.klause.formats.nl

import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs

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
}
