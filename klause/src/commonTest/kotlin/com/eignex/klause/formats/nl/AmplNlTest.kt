package com.eignex.klause.formats.nl

import com.eignex.klause.ir.LinearSourceProblem
import com.eignex.klause.ir.LinearSourceVariable
import com.eignex.klause.ir.SemanticRational.Companion.ofLong
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertTrue

class AmplNlTest {
    @Test
    fun `the discrete header should preserve linear variable order`() {
        val model = AmplNl.parse(
            """
            g3 1 1 0
             3 0 0 0 0
             0 0
             0 0
             0 0 0
             0 0 0 1
             1 1 0 0 0
             0 0
             0 0
             0 0 0 0 0
            b
            3
            0 0 1
            2 -7
            """.trimIndent(),
        )

        assertEquals(
            listOf(
                LinearSourceVariable("x0", false),
                LinearSourceVariable("x1", true, ofLong(0), ofLong(1)),
                LinearSourceVariable("x2", true, ofLong(-7)),
            ),
            (model.source as LinearSourceProblem).variables,
        )
    }

    @Test
    fun `binary input should be rejected explicitly`() {
        val error = assertFailsWith<AmplNlFormatException> { AmplNl.parse("b3 1 1 0\n") }

        assertTrue("binary NL input is unsupported" in error.message.orEmpty())
    }
}
