package com.eignex.klause.cli
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue

class DimacsModeTest {

    private fun cnf(text: String): String = sourceFile(".cnf", text).absolutePath

    @Test
    fun `a satisfiable cnf should print s SATISFIABLE with a full signed model line`() {
        val out = captureStdout { main(arrayOf(cnf("p cnf 2 2\n1 2 0\n-1 0\n"))) }
        assertTrue("s SATISFIABLE" in out, out)
        val model = out.lines().first { it.startsWith("v ") }.removePrefix("v ").trim().split(" ")
        assertTrue(model.last() == "0", "model line must terminate with 0: $out")
        assertTrue(model.dropLast(1).map { it.toInt() }.toSet() == setOf(-1, 2), "expected x1=false x2=true: $out")
    }

    @Test
    fun `BVE contradictions should print UNSATISFIABLE without a load error`() {
        for (text in listOf(
            "p cnf 1 2\n1 0\n-1 0\n",
            "p cnf 2 4\n1 2 0\n1 -2 0\n-1 2 0\n-1 -2 0\n",
        )) {
            val out = acceptedCli("--presolve", "off,+bve", cnf(text))

            assertTrue("s UNSATISFIABLE" in out.lines(), out)
            assertTrue(out.lines().none { it.startsWith("v ") }, out)
        }
    }

    @Test
    fun `all-solutions dimacs output prints every enumerated model`() {
        val out = acceptedCli("-a", cnf("p cnf 3 1\n1 2 0\n"))
        val models = out.lines().filter { it.startsWith("v ") }

        assertTrue("s SATISFIABLE" in out.lines(), out)
        assertEquals(6, models.size, out)
        assertEquals(6, models.toSet().size, out)
    }
}
