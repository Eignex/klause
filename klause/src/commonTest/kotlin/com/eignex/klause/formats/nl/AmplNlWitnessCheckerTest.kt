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
}
