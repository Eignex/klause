package com.eignex.klause.cli

import org.junit.runner.RunWith
import org.junit.runners.Parameterized
import kotlin.test.Test
import kotlin.test.assertFalse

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

    private val fzn = sourceFile(".fzn", "var int: x :: output_var; constraint int_eq(x, 5); solve satisfy;")

    @Test
    fun `overridden declaration bounds are reported beside the verdict`() {
        val out = acceptedCli("--unbounded-int-hi", "3", "-o", mode, fzn.absolutePath)

        assertMentions(out, status, label, upperBound)
    }

    @Test
    fun `source semantics are omitted without overrides`() {
        val out = acceptedCli("-o", mode, fzn.absolutePath)

        assertFalse(label in out, out)
    }
}
