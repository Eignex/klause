package com.eignex.klause.formats.nl

import com.eignex.klause.ir.LinearSourceProblem
import com.eignex.klause.ir.LinearSourceVariable
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SemanticRational.Companion.ofLong
import com.eignex.klause.ir.SourceTolerance
import com.eignex.util.io.ByteSource
import com.eignex.util.numbers.BigFraction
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
    fun `exact binary input should keep the value encoded in each byte order`() {
        val bodies = listOf(
            "62349a9999999999b93f",
            "62343fb999999999999a",
        )
        for ((index, body) in bodies.withIndex()) {
            val header = """
                b3 1 1 0
                 1 0 0 0 0
                 0 0
                 0 0
                 0 0 0
                 0 0 ${index + 1} 1
                 0 0 0 0 0
                 0 0
                 0 0
                 0 0 0 0 0
            """.trimIndent().encodeToByteArray() + 10.toByte()
            val overrides = SemanticOverrides(feasibilityTolerance = SourceTolerance())
            val bytes = (header + body.hexToByteArray()).iterator()
            val chunks = object : ByteSource {
                override fun next(): ByteArray? = if (bytes.hasNext()) byteArrayOf(bytes.nextByte()) else null

                override fun close() = Unit
            }

            val source = chunks.use { AmplNl.parse(it, overrides) }.source as LinearSourceProblem

            val expected = SemanticRational.fromFraction(requireNotNull(BigFraction.ofDouble(0.1)))
            assertEquals(LinearSourceVariable("x0", false, expected, expected), source.variables.single())
        }
    }

    @Test
    fun `character sources should reject binary input explicitly`() {
        val error = assertFailsWith<AmplNlFormatException> { AmplNl.parse("b3 1 1 0\n") }

        assertTrue("binary NL input requires a byte source" in error.message.orEmpty())
    }
}
