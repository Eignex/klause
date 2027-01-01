package com.eignex.klause.cli.sat

import java.io.ByteArrayOutputStream
import java.io.File
import java.io.PrintStream
import java.nio.file.Files
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue

class SatMainTest {
    @Test
    fun `dimacs cnf solves sat and unsat instances`() = withTempDir { dir ->
        val sat = dir.resolve("sat.cnf").apply {
            writeText(
                """
                p cnf 2 2
                1 2 0
                -1 2 0
                """.trimIndent(),
            )
        }
        val unsat = dir.resolve("unsat.cnf").apply {
            writeText(
                """
                p cnf 1 2
                1 0
                -1 0
                """.trimIndent(),
            )
        }

        val (satCode, satOut) = capture { runSatCli(arrayOf(sat.absolutePath)) }
        val (unsatCode, unsatOut) = capture { runSatCli(arrayOf(unsat.absolutePath)) }

        assertEquals(0, satCode)
        assertTrue("s SATISFIABLE" in satOut, satOut)
        assertTrue("2 0" in satOut, satOut)
        assertEquals(0, unsatCode)
        assertTrue("s UNSATISFIABLE" in unsatOut, unsatOut)
    }

    @Test
    fun `wcnf maxsat finds optimal cost and model`() = withTempDir { dir ->
        val wcnf = dir.resolve("tiny.wcnf").apply {
            writeText(
                """
                h 1 2 0
                5 -1 0
                2 -2 0
                """.trimIndent(),
            )
        }

        val (code, out) = capture { runSatCli(arrayOf(wcnf.absolutePath)) }

        assertEquals(0, code)
        assertTrue("o 2" in out, out)
        assertTrue("s OPTIMUM FOUND" in out, out)
        assertTrue("v 01" in out, out)
    }

    @Test
    fun `opb optimization finds optimal cost and witness`() = withTempDir { dir ->
        val opb = dir.resolve("tiny.opb").apply {
            writeText(
                """
                * #variable= 2 #constraint= 1
                min: 3 x1 1 x2 ;
                +1 x1 +1 x2 >= 1 ;
                """.trimIndent(),
            )
        }

        val (code, out) = capture { runSatCli(arrayOf(opb.absolutePath)) }

        assertEquals(0, code)
        assertTrue("o 1" in out, out)
        assertTrue("s OPTIMUM FOUND" in out, out)
        assertTrue("v -x1 x2" in out, out)
    }

    @Test
    fun `xcsp3 maximization reports optimal original score`() = withTempDir { dir ->
        val xml = dir.resolve("max.xml").apply {
            writeText(
                """
                <instance format="XCSP3" type="COP">
                  <variables>
                    <var id="x"> 1..4 </var>
                    <var id="y"> 1..4 </var>
                  </variables>
                  <constraints>
                    <intension> le(add(x,y),5) </intension>
                  </constraints>
                  <objectives>
                    <maximize type="sum"> x y </maximize>
                  </objectives>
                </instance>
                """.trimIndent(),
            )
        }

        val (code, out) = capture { runSatCli(arrayOf(xml.absolutePath)) }

        assertEquals(0, code)
        assertTrue("o 5" in out, out)
        assertTrue("s OPTIMUM FOUND" in out, out)
        assertTrue("<instantiation>" in out, out)
    }

    @Test
    fun `local search engine solves discrete cnf instance`() = withTempDir { dir ->
        val sat = dir.resolve("ls.cnf").apply {
            writeText(
                """
                p cnf 2 2
                1 2 0
                -1 2 0
                """.trimIndent(),
            )
        }

        val (code, out) = capture { runSatCli(arrayOf("-e", "ls", "-r", "1", sat.absolutePath)) }

        assertEquals(0, code)
        assertTrue("s SATISFIABLE" in out, out)
    }

    @Test
    fun `unknown format returns error exit code`() = withTempDir { dir ->
        val file = dir.resolve("bad.txt").apply { writeText("hello") }

        val (code, _) = capture { runSatCli(arrayOf(file.absolutePath)) }

        assertEquals(2, code)
    }

    private fun withTempDir(block: (File) -> Unit) {
        val dir = Files.createTempDirectory("klause-sat-test").toFile()
        try {
            block(dir)
        } finally {
            dir.deleteRecursively()
        }
    }

    private fun capture(block: () -> Int): Pair<Int, String> {
        val savedOut = System.out
        val savedErr = System.err
        val out = ByteArrayOutputStream()
        val err = ByteArrayOutputStream()
        return try {
            System.setOut(PrintStream(out))
            System.setErr(PrintStream(err))
            block() to out.toString()
        } finally {
            System.setOut(savedOut)
            System.setErr(savedErr)
        }
    }
}
