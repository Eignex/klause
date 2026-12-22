package com.eignex.klause.cli

import java.io.File
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue

class OpbModeTest {

    private fun opb(text: String): String = File.createTempFile("opb", ".opb").apply {
        writeText(text)
        deleteOnExit()
    }.absolutePath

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
    fun `an optimisation instance should prove the objective optimum`() {
        val out = captureStdout {
            main(
                arrayOf(
                    "-e",
                    "bt",
                    opb(
                        "min: 1 x1 +2 x2 +3 x3 +4 x4 ;\n" +
                            "+1 x1 +1 x2 >= 1 ;\n" +
                            "+1 x2 +1 x3 +1 x4 >= 1 ;\n" +
                            "+1 x1 +1 x3 +1 x4 >= 2 ;\n",
                    ),
                ),
            )
        }
        assertTrue("s OPTIMUM FOUND" in out, out)
        assertTrue("o 4" in out.lines().map { it.trim() }, "expected optimum cost 4: $out")
    }

    @Test
    fun `an infeasible instance should print s UNSATISFIABLE`() {
        val out = captureStdout { main(arrayOf(opb("+1 x1 >= 1 ;\n+1 x1 <= 0 ;\n"))) }
        assertTrue("s UNSATISFIABLE" in out, out)
    }

    @Test
    fun `the opb extension and the explicit format should both route to the OPB front-end`() {
        val path = opb("+1 x1 >= 1 ;\n")
        val byExt = captureStdout { main(arrayOf(path)) }
        val byFormat = captureStdout { main(arrayOf("--format", "opb", path)) }
        assertTrue("s SATISFIABLE" in byExt && "s SATISFIABLE" in byFormat, "$byExt\n---\n$byFormat")
    }

    @Test
    fun `a hard-only wbo instance with zero top should print s UNSATISFIABLE`() {
        val out = captureStdout { main(arrayOf("-e", "bt", opb("soft: 0 ;\n+1 x1 >= 1 ;\n"))) }
        assertTrue("s UNSATISFIABLE" in out, out)
    }

    @Test
    fun `a hard-only wbo instance with positive top should prove optimum zero`() {
        val out = captureStdout { main(arrayOf("-e", "bt", opb("soft: 1 ;\n+1 x1 >= 1 ;\n"))) }
        assertTrue("s OPTIMUM FOUND" in out, out)
        assertTrue("o 0" in out.lines().map { it.trim() }, "expected optimum cost 0: $out")
    }

    @Test
    fun `an optimisation instance whose objective sum exceeds Long should report the exact optimum`() {
        val source = """
            min: 9223372036854775807 x1 1 x2 ;
            1 x1 1 x2 = 2 ;
        """.trimIndent() + "\n"

        val out = captureStdout { main(arrayOf(opb(source))) }

        assertTrue("s OPTIMUM FOUND" in out, out)
        assertTrue("o 9223372036854775808" in out.lines().map { it.trim() }, "expected exact optimum: $out")
    }

    @Test
    fun `an optimisation instance with competing sums beyond Long should prove the exact minimum`() {
        val source = """
            min: 9223372036854775807 x1 1 x2 2 x3 ;
            1 x1 = 1 ;
            1 x2 1 x3 >= 1 ;
        """.trimIndent() + "\n"

        val out = captureStdout { main(arrayOf("-e", "bt", opb(source))) }

        assertTrue("s OPTIMUM FOUND" in out, out)
        assertTrue("o 9223372036854775808" in out.lines().map { it.trim() }, "expected exact optimum: $out")
    }
}
