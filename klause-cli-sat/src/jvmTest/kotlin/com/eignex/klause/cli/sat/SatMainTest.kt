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
    fun `dimacs cnf solves satisfiable instance`() = withTempDir { dir ->
        val sat = dir.resolve("sat.cnf").apply {
            writeText(
                """
                p cnf 2 2
                1 2 0
                -1 2 0
                """.trimIndent(),
            )
        }

        val result = capture { runSatCli(arrayOf(sat.absolutePath)) }

        assertEquals(0, result.code)
        assertTrue("s SATISFIABLE" in result.stdout, result.stdout)
        assertTrue("2 0" in result.stdout, result.stdout)
    }

    @Test
    fun `dimacs cnf proves unsatisfiable instance`() = withTempDir { dir ->
        val unsat = dir.resolve("unsat.cnf").apply {
            writeText(
                """
                p cnf 1 2
                1 0
                -1 0
                """.trimIndent(),
            )
        }

        val result = capture { runSatCli(arrayOf(unsat.absolutePath)) }

        assertEquals(0, result.code)
        assertTrue("s UNSATISFIABLE" in result.stdout, result.stdout)
    }

    @Test
    fun `dimacs cnf with unreferenced variable publishes valid witness`() = withTempDir { dir ->
        val sparse = dir.resolve("sparse.cnf").apply {
            writeText(
                """
                p cnf 2 1
                2 0
                """.trimIndent(),
            )
        }

        val result = capture { runSatCli(arrayOf(sparse.absolutePath)) }

        assertEquals(0, result.code)
        assertTrue("s SATISFIABLE" in result.stdout, result.stdout)
        assertTrue(" 2 0" in result.stdout, result.stdout)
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

        val result = capture { runSatCli(arrayOf(wcnf.absolutePath)) }

        assertEquals(0, result.code)
        assertTrue("o 2" in result.stdout, result.stdout)
        assertTrue("s OPTIMUM FOUND" in result.stdout, result.stdout)
        assertTrue("v 01" in result.stdout, result.stdout)
    }

    @Test
    fun `wcnf maxsat with unused declared variables preserves optimal cost`() = withTempDir { dir ->
        val wcnf = dir.resolve("sparse.wcnf").apply {
            writeText(
                """
                p wcnf 4 3 10
                10 1 2 0
                5 -1 0
                2 -2 0
                """.trimIndent(),
            )
        }

        val result = capture { runSatCli(arrayOf(wcnf.absolutePath)) }

        assertEquals(0, result.code)
        assertTrue("o 2" in result.stdout, result.stdout)
        assertTrue("s OPTIMUM FOUND" in result.stdout, result.stdout)
        assertTrue("v 01" in result.stdout, result.stdout)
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

        val result = capture { runSatCli(arrayOf(opb.absolutePath)) }

        assertEquals(0, result.code)
        assertTrue("o 1" in result.stdout, result.stdout)
        assertTrue("s OPTIMUM FOUND" in result.stdout, result.stdout)
        assertTrue("v -x1 x2" in result.stdout, result.stdout)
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

        val result = capture { runSatCli(arrayOf(xml.absolutePath)) }

        assertEquals(0, result.code)
        assertTrue("o 5" in result.stdout, result.stdout)
        assertTrue("s OPTIMUM FOUND" in result.stdout, result.stdout)
        assertTrue("<instantiation>" in result.stdout, result.stdout)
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

        val result = capture { runSatCli(arrayOf("-e", "ls", "-r", "1", sat.absolutePath)) }

        assertEquals(0, result.code)
        assertTrue("s SATISFIABLE" in result.stdout, result.stdout)
    }

    @Test
    fun `unrecognized extension fails unless format flag is given`() = withTempDir { dir ->
        val file = dir.resolve("problem.txt").apply {
            writeText(
                """
                p cnf 1 1
                1 0
                """.trimIndent(),
            )
        }

        val rejected = capture { runSatCli(arrayOf(file.absolutePath)) }
        val accepted = capture { runSatCli(arrayOf("--format", "dimacs", file.absolutePath)) }

        assertEquals(2, rejected.code)
        assertTrue(".txt" in rejected.stderr, rejected.stderr)
        assertEquals(0, accepted.code)
        assertTrue("s SATISFIABLE" in accepted.stdout, accepted.stdout)
    }

    @Test
    fun `unknown option reports flag and returns error exit code`() = withTempDir { dir ->
        val sat = dir.resolve("sat.cnf").apply {
            writeText(
                """
                p cnf 1 1
                1 0
                """.trimIndent(),
            )
        }

        val rejected = capture { runSatCli(arrayOf("--bogus", sat.absolutePath)) }

        assertEquals(2, rejected.code)
        assertTrue("--bogus" in rejected.stderr, rejected.stderr)
    }

    @Test
    fun `missing file reports path and returns error exit code`() = withTempDir { dir ->
        val missing = dir.resolve("absent.cnf")

        val rejected = capture { runSatCli(arrayOf(missing.absolutePath)) }

        assertEquals(2, rejected.code)
        assertTrue("absent.cnf" in rejected.stderr, rejected.stderr)
    }

    private data class RunOutput(val code: Int, val stdout: String, val stderr: String)

    private fun withTempDir(block: (File) -> Unit) {
        val dir = Files.createTempDirectory("klause-sat-test").toFile()
        try {
            block(dir)
        } finally {
            dir.deleteRecursively()
        }
    }

    private fun capture(block: () -> Int): RunOutput {
        val savedOut = System.out
        val savedErr = System.err
        val out = ByteArrayOutputStream()
        val err = ByteArrayOutputStream()
        return try {
            System.setOut(PrintStream(out))
            System.setErr(PrintStream(err))
            RunOutput(block(), out.toString(), err.toString())
        } finally {
            System.setOut(savedOut)
            System.setErr(savedErr)
        }
    }
}
