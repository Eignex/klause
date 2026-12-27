package com.eignex.klause.cli
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue

class DimacsModeTest {

    private fun cnf(text: String): String = sourceFile(".cnf", text).absolutePath

    @Test
    fun `debug should print runtime counters with a terminal admission result`() {
        val out = acceptedCli("--debug", cnf("p cnf 1 2\n1 0\n-1 0\n"))

        assertMentions(out, "s UNSATISFIABLE", "c runtimeDebug=true", "c jvmCompilationSupported=")
    }

    @Test
    fun `a satisfiable cnf should print s SATISFIABLE with a full signed model line`() {
        val out = captureStdout { main(arrayOf(cnf("p cnf 2 2\n1 2 0\n-1 0\n"))) }
        assertTrue("s SATISFIABLE" in out, out)
        val model = out.lines().first { it.startsWith("v ") }.removePrefix("v ").trim().split(" ")
        assertTrue(model.last() == "0", "model line must terminate with 0: $out")
        assertTrue(model.dropLast(1).map { it.toInt() }.toSet() == setOf(-1, 2), "expected x1=false x2=true: $out")
    }

    @Test
    fun `a contradictory cnf should print s UNSATISFIABLE`() {
        val out = captureStdout { main(arrayOf(cnf("p cnf 1 2\n1 0\n-1 0\n"))) }
        assertTrue("s UNSATISFIABLE" in out, out)
        assertTrue("SATISFIABLE" !in out.replace("UNSATISFIABLE", ""), out)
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
    fun `the statistics block should print the solutions count and search counters as c comments`() {
        val out = captureStdout { main(arrayOf("-s", cnf("p cnf 2 2\n1 2 0\n-1 0\n"))) }
        assertTrue(out.lines().any { it.startsWith("v ") }, out)
        assertMentions(
            out, "s SATISFIABLE", "c solutions=1",
            "c nodes=", "c failures=", "c restarts=", "c propagations=", "c learned=",
        )
        assertTrue(
            out.lines().any { it.startsWith("c ") && "=" in it && "solveTime" !in it },
            "expected c stat lines: $out",
        )
    }

    @Test
    fun `the cnf extension and the explicit format should both route to the DIMACS front-end`() {
        val path = cnf("p cnf 1 1\n1 0\n")
        val byExt = captureStdout { main(arrayOf(path)) }
        val byFormat = captureStdout { main(arrayOf("--format", "dimacs", path)) }
        assertTrue("s SATISFIABLE" in byExt && "s SATISFIABLE" in byFormat, "$byExt\n---\n$byFormat")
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
