package com.eignex.klause.cli

import org.junit.runner.RunWith
import org.junit.runners.Parameterized
import java.io.File
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertTrue

@RunWith(Parameterized::class)
class StructuredOutputSourceSemanticsTest(
    private val mode: String,
    private val status: String,
    private val label: String,
    private val upperBound: String,
) {
    companion object {
        @JvmStatic
        @Parameterized.Parameters(name = "{0}")
        fun modes(): List<Array<String>> = listOf(
            arrayOf("json", """"status": "unsatisfiable"""", "sourceSemantics", """"unbounded-int-hi": 3"""),
            arrayOf("human", "status: unsatisfiable", "source-semantics", "unbounded-int-hi=3"),
            arrayOf("status", "status: unsatisfiable", "source-semantics", "unbounded-int-hi=3"),
        )
    }

    private val fzn = File.createTempFile("source-semantics", ".fzn").apply {
        writeText(
            "var int: x :: output_var;\n" +
                "constraint int_eq(x, 5);\n" +
                "solve satisfy;\n",
        )
        deleteOnExit()
    }

    @Test
    fun `overridden declaration bounds are reported beside the verdict`() {
        val out = captureStdout {
            assertEquals(0, runCli(arrayOf("--unbounded-int-hi", "3", "-o", mode, fzn.absolutePath)))
        }

        assertTrue(status in out, out)
        assertTrue(label in out, out)
        assertTrue(upperBound in out, out)
    }

    @Test
    fun `source semantics are omitted without overrides`() {
        val out = captureStdout { assertEquals(0, runCli(arrayOf("-o", mode, fzn.absolutePath))) }

        assertFalse(label in out, out)
    }
}
