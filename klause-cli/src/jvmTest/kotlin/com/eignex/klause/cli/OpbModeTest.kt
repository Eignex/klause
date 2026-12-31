package com.eignex.klause.cli

import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue

class OpbModeTest {

    private fun opb(text: String): String = sourceFile(".opb", text).absolutePath

    @Test
    fun `a satisfiable pseudo-boolean instance should print s SATISFIABLE with a full literal model line`() {
        val out = captureStdout { main(arrayOf(opb("+1 x1 +1 x2 +1 x3 >= 2 ;\n"))) }
        assertTrue("s SATISFIABLE" in out, out)
        val model = out.lines().first { it.startsWith("v ") }.removePrefix("v ").trim().split(" ")
        assertTrue(
            model.map { it.removePrefix("-") }.toSet() == setOf("x1", "x2", "x3"),
            "model must cover all vars: $out",
        )
        assertTrue(model.count { !it.startsWith("-") } >= 2, "at least two vars must be true: $out")
    }

    @Test
    fun `the model line should list only declared variables not reified product indicators`() {
        val out = captureStdout { main(arrayOf(opb("+1 x1 x2 >= 1 ;\n"))) }
        assertTrue("s SATISFIABLE" in out, out)
        val model = out.lines().first { it.startsWith("v ") }.removePrefix("v ").trim().split(" ")
        assertEquals(setOf("x1", "x2"), model.map { it.removePrefix("-") }.toSet(), "only declared vars: $out")
    }

    @Test
    fun `an optimisation instance with competing sums beyond Long should prove the exact minimum`() {
        val source = """
            min: 9223372036854775807 x1 1 x2 2 x3 ;
            1 x1 = 1 ;
            1 x2 1 x3 >= 1 ;
        """.trimIndent() + "\n"

        val out = captureStdout { main(arrayOf("-e", "bt", opb(source))) }

        assertPrints(out, "s OPTIMUM FOUND", "o 9223372036854775808")
    }
}
