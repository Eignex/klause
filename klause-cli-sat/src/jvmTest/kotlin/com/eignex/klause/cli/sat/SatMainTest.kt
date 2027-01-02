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
                p wcnf 5 3 10
                10 3 4 0
                5 -3 0
                2 -4 0
                """.trimIndent(),
            )
        }

        val result = capture { runSatCli(arrayOf(wcnf.absolutePath)) }

        assertEquals(0, result.code)
        assertTrue("o 2" in result.stdout, result.stdout)
        assertTrue("s OPTIMUM FOUND" in result.stdout, result.stdout)
        val model = result.stdout.lineSequence().first { it.startsWith("v ") }.removePrefix("v ").trim()
        assertEquals(5, model.length, result.stdout)
        assertEquals('0', model[2], result.stdout)
        assertEquals('1', model[3], result.stdout)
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

    @Test
    fun `presolve eliminates variables and reconstructs a valid dimacs witness`() = withTempDir { dir ->
        val cnf = dir.resolve("bve.cnf").apply {
            writeText(
                """
                p cnf 4 5
                1 2 0
                -1 3 0
                2 4 0
                -2 -4 0
                -3 4 0
                """.trimIndent(),
            )
        }

        val withPresolve = capture { runSatCli(arrayOf("--presolve", "aggressive", cnf.absolutePath)) }

        assertEquals(0, withPresolve.code)
        assertTrue("s SATISFIABLE" in withPresolve.stdout, withPresolve.stdout)
        val lits = withPresolve.stdout.lineSequence()
            .first { it.startsWith("v ") }
            .removePrefix("v ")
            .trim()
            .split(' ')
            .map { it.toInt() }
            .filter { it != 0 }
            .toSet()
        assertEquals(4, lits.size, withPresolve.stdout)
        assertTrue((1 in lits || 2 in lits) && (-1 in lits || 3 in lits), withPresolve.stdout)
        assertTrue((2 in lits || 4 in lits) && (-2 in lits || -4 in lits), withPresolve.stdout)
        assertTrue(-3 in lits || 4 in lits, withPresolve.stdout)
    }

    @Test
    fun `presolve proves unsatisfiable dimacs instance before search`() = withTempDir { dir ->
        // Variables 1..8 are free; variables 9..11 form a failed-literal contradiction with no unit clauses.
        val unsat = dir.resolve("failed-lit.cnf").apply {
            writeText(
                """
                p cnf 11 10
                1 2 0
                3 4 0
                5 6 0
                7 8 0
                -9 10 0
                -10 11 0
                -9 -11 0
                9 10 0
                9 -11 0
                -10 -11 0
                """.trimIndent(),
            )
        }

        val withPresolve = capture {
            runSatCli(arrayOf("--presolve", "aggressive", "--node-limit", "1", unsat.absolutePath))
        }
        val withoutPresolve = capture {
            runSatCli(arrayOf("--presolve", "off", "--node-limit", "1", unsat.absolutePath))
        }

        assertEquals(0, withPresolve.code)
        assertTrue("s UNSATISFIABLE" in withPresolve.stdout, withPresolve.stdout)
        assertEquals(0, withoutPresolve.code)
        assertTrue("s UNKNOWN" in withoutPresolve.stdout, withoutPresolve.stdout)
    }

    @Test
    fun `invalid presolve spec reports token and returns error exit code`() = withTempDir { dir ->
        val sat = dir.resolve("sat.cnf").apply {
            writeText(
                """
                p cnf 1 1
                1 0
                """.trimIndent(),
            )
        }

        val rejected = capture { runSatCli(arrayOf("--presolve", "+bogus-pass", sat.absolutePath)) }
        val accepted = capture { runSatCli(arrayOf("--presolve", "off", sat.absolutePath)) }

        assertEquals(2, rejected.code)
        assertTrue("bogus-pass" in rejected.stderr, rejected.stderr)
        assertEquals(0, accepted.code)
        assertTrue("s SATISFIABLE" in accepted.stdout, accepted.stdout)
    }

    @Test
    fun `comma-only presolve spec reports token and returns error exit code`() = withTempDir { dir ->
        val sat = dir.resolve("sat.cnf").apply {
            writeText(
                """
                p cnf 1 1
                1 0
                """.trimIndent(),
            )
        }

        val rejected = capture { runSatCli(arrayOf("--presolve", ",", sat.absolutePath)) }
        val accepted = capture { runSatCli(arrayOf("--presolve", "off", sat.absolutePath)) }

        assertEquals(2, rejected.code)
        assertTrue("," in rejected.stderr, rejected.stderr)
        assertEquals(0, accepted.code)
        assertTrue("s SATISFIABLE" in accepted.stdout, accepted.stdout)
    }

    @Test
    fun `portfolio engine solves satisfiable dimacs instance`() = withTempDir { dir ->
        val sat = dir.resolve("sat.cnf").apply {
            writeText(
                """
                p cnf 3 3
                1 2 0
                -1 2 0
                -2 3 0
                """.trimIndent(),
            )
        }

        val satResult = capture { runSatCli(arrayOf("-e", "portfolio", "--presolve", "off", sat.absolutePath)) }

        assertEquals(0, satResult.code)
        assertTrue("s SATISFIABLE" in satResult.stdout, satResult.stdout)
        assertTrue(" 2 " in satResult.stdout && " 3 0" in satResult.stdout, satResult.stdout)
    }

    @Test
    fun `portfolio engine proves unsatisfiable dimacs instance`() = withTempDir { dir ->
        val unsat = dir.resolve("unsat.cnf").apply {
            writeText(
                """
                p cnf 2 4
                1 2 0
                -1 2 0
                1 -2 0
                -1 -2 0
                """.trimIndent(),
            )
        }

        val unsatResult = capture { runSatCli(arrayOf("-e", "portfolio", "--presolve", "off", unsat.absolutePath)) }

        assertEquals(0, unsatResult.code)
        assertTrue("s UNSATISFIABLE" in unsatResult.stdout, unsatResult.stdout)
    }

    @Test
    fun `multi-core portfolio optimizes wcnf maxsat instance`() = withTempDir { dir ->
        val wcnf = dir.resolve("opt.wcnf").apply {
            writeText(
                """
                p wcnf 4 5 20
                20 1 2 0
                20 3 4 0
                5 -1 0
                2 -2 0
                3 -3 0
                """.trimIndent(),
            )
        }

        val wcnfResult = capture { runSatCli(arrayOf("-p", "2", "--presolve", "off", wcnf.absolutePath)) }

        assertEquals(0, wcnfResult.code)
        assertTrue("o 2" in wcnfResult.stdout, wcnfResult.stdout)
        assertTrue("s OPTIMUM FOUND" in wcnfResult.stdout, wcnfResult.stdout)
    }

    @Test
    fun `multi-core portfolio optimizes xcsp3 maximization instance`() = withTempDir { dir ->
        val xcsp = dir.resolve("max.xml").apply {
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

        val xcspResult = capture { runSatCli(arrayOf("-e", "portfolio", "-p", "2", xcsp.absolutePath)) }

        assertEquals(0, xcspResult.code)
        assertTrue("o 5" in xcspResult.stdout, xcspResult.stdout)
        assertTrue("s OPTIMUM FOUND" in xcspResult.stdout, xcspResult.stdout)
    }

    @Test
    fun `parallelism flag rejects non-portfolio engine`() = withTempDir { dir ->
        val sat = dir.resolve("sat.cnf").apply {
            writeText(
                """
                p cnf 1 1
                1 0
                """.trimIndent(),
            )
        }

        val badEngine = capture { runSatCli(arrayOf("-e", "cp", "-p", "2", sat.absolutePath)) }
        val accepted = capture { runSatCli(arrayOf("-e", "portfolio", "-p", "2", sat.absolutePath)) }

        assertEquals(2, badEngine.code)
        assertTrue("--parallelism" in badEngine.stderr, badEngine.stderr)
        assertEquals(0, accepted.code)
        assertTrue("s SATISFIABLE" in accepted.stdout, accepted.stdout)
    }

    @Test
    fun `parallelism flag rejects non-positive core count`() = withTempDir { dir ->
        val sat = dir.resolve("sat.cnf").apply {
            writeText(
                """
                p cnf 1 1
                1 0
                """.trimIndent(),
            )
        }

        val badCount = capture { runSatCli(arrayOf("-p", "0", sat.absolutePath)) }
        val accepted = capture { runSatCli(arrayOf("-p", "1", sat.absolutePath)) }

        assertEquals(2, badCount.code)
        assertTrue("-p" in badCount.stderr, badCount.stderr)
        assertEquals(0, accepted.code)
        assertTrue("s SATISFIABLE" in accepted.stdout, accepted.stdout)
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
