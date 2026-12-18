package com.eignex.klause.cli

import com.eignex.klause.cli.command.parseSolveOptions
import java.io.ByteArrayInputStream
import java.io.File
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertTrue

class KlauseCommandTest {
    @Test
    fun `version flag prints build info and exits zero`() {
        var code = -1
        val out = captureStdout { code = runCli(arrayOf("--version")) }

        assertEquals(0, code)
        assertTrue(BuildInfo.versionLine() in out, out)
    }

    @Test
    fun `empty arguments print usage to stderr and exit two`() {
        var code = -1
        val err = captureStderr { code = runCli(emptyArray()) }

        assertEquals(2, code)
        assertTrue("Usage: klause" in err, err)
    }

    @Test
    fun `params subcommand lists grouped parameters with descriptions and filters by category or substring`() {
        var code = -1
        val full = captureStdout { code = runCli(arrayOf("params")) }
        assertEquals(0, code)
        assertTrue("node-limit" in full, full)
        assertTrue("KLAUSE_ENGINE" in full, full)
        assertTrue("Backtrack / CP-SAT" in full, full)
        assertTrue("vsids" in full, full)
        assertTrue("(default: min-bound-support)" in full, full)

        val filtered = captureStdout { code = runCli(arrayOf("params", "luby")) }
        assertEquals(0, code)
        assertTrue("luby" in filtered, filtered)
        assertTrue("(default: per-arm)" in filtered, filtered)
        assertTrue("Luby restart sequence base unit" in filtered, filtered)
        assertFalse("KLAUSE_ENGINE" in filtered, filtered)

        val presolveOnly = captureStdout { code = runCli(arrayOf("params", "--category", "presolve")) }
        assertEquals(0, code)
        assertTrue("presolve-max-rounds" in presolveOnly, presolveOnly)
        assertTrue("(default: markowitz)" in presolveOnly, presolveOnly)
        assertFalse("luby" in presolveOnly, presolveOnly)

        val badErr = captureStderr { code = runCli(arrayOf("params", "--category", "bogus")) }
        assertEquals(2, code, badErr)
        assertTrue("--category" in badErr, badErr)
    }

    @Test
    fun `formats subcommand lists all formats including lp and nl`() {
        var code = -1
        val out = captureStdout { code = runCli(arrayOf("formats")) }

        assertEquals(0, code)
        for (format in listOf("minizinc", "xcsp3", "smtlib", "dimacs", "opb", "wcnf", "mps", "lp", "nl")) {
            assertTrue(format in out, "missing $format:\n$out")
        }
    }

    @Test
    fun `completions subcommand generates scripts for bash zsh and fish`() {
        for (shell in listOf("bash", "zsh", "fish")) {
            var code = -1
            val out = captureStdout { code = runCli(arrayOf("completions", shell)) }

            assertEquals(0, code, shell)
            assertTrue("klause" in out, "$shell:\n$out")
        }
    }

    @Test
    fun `solve rejects unknown flags with exit code two`() {
        val cnf = File.createTempFile("strict", ".cnf").apply {
            writeText("p cnf 1 1\n1 0\n")
            deleteOnExit()
        }
        var code = -1
        val err = captureStderr { code = runCli(arrayOf("--bogus-flag", cnf.absolutePath)) }

        assertEquals(2, code, err)
        assertTrue("--bogus-flag" in err, err)
    }

    @Test
    fun `later engine flag overrides earlier engine flag for wrapper compatibility`() {
        val opts = parseSolveOptions(arrayOf("-e", "ls", "-e", "cp"))
        assertEquals("cp", opts.engine)
    }

    @Test
    fun `solve rejects unrecognized extensions without format and accepts explicit format`() {
        val unknown = File.createTempFile("model", ".unknown").apply {
            writeText("var 1..2: x :: output_var;\nsolve satisfy;\n")
            deleteOnExit()
        }
        var solveCode = -1
        val solveErr = captureStderr { solveCode = runCli(arrayOf(unknown.absolutePath)) }
        assertEquals(2, solveCode, solveErr)
        assertTrue("unrecognized file extension" in solveErr, solveErr)

        var explicitCode = -1
        val explicitOut = captureStdout {
            explicitCode = runCli(arrayOf("--format", "minizinc", unknown.absolutePath))
        }
        assertEquals(0, explicitCode)
        assertTrue("x = " in explicitOut, explicitOut)
    }

    @Test
    fun `flatzinc specific flags are rejected for non minizinc formats`() {
        val cnf = File.createTempFile("scoped", ".cnf").apply {
            writeText("p cnf 1 1\n1 0\n")
            deleteOnExit()
        }
        for (args in listOf(
            arrayOf("--output-objective", cnf.absolutePath),
            arrayOf("--output-complete-assignment", cnf.absolutePath),
            arrayOf("--ozn", "model.ozn", cnf.absolutePath),
        )) {
            var code = -1
            val err = captureStderr { code = runCli(args) }
            assertEquals(2, code, err)
            assertTrue("MiniZinc/FlatZinc" in err, err)
        }
    }

    @Test
    fun `boolean source flags accept both toggle and legacy true false forms`() {
        assertTrue(
            parseSolveOptions(arrayOf("--source-tolerance-envelope")).sourceOptions.linearToleranceEnvelope,
        )
        assertFalse(
            parseSolveOptions(arrayOf("--no-source-tolerance-envelope")).sourceOptions.linearToleranceEnvelope,
        )
        assertTrue(
            parseSolveOptions(arrayOf("--source-tolerance-envelope", "true")).sourceOptions.linearToleranceEnvelope,
        )
        assertFalse(
            parseSolveOptions(arrayOf("--source-tolerance-envelope=false")).sourceOptions.linearToleranceEnvelope,
        )
    }

    @Test
    fun `time limit accepts human readable durations`() {
        assertEquals(30_000L, parseSolveOptions(arrayOf("-t", "30s")).timeLimitMs)
        assertEquals(90_000L, parseSolveOptions(arrayOf("--time-limit=1m30s")).timeLimitMs)
    }

    @Test
    fun `stdin reads a text format when format is specified and rejects missing format or binary nl`() {
        val previous = System.`in`
        try {
            System.setIn(ByteArrayInputStream("p cnf 1 1\n1 0\n".toByteArray()))
            var code = -1
            val out = captureStdout { code = runCli(arrayOf("--format", "dimacs", "-")) }
            assertEquals(0, code)
            assertTrue("s SATISFIABLE" in out, out)

            var missingFmtCode = -1
            val missingFmtErr = captureStderr { missingFmtCode = runCli(arrayOf("-")) }
            assertEquals(2, missingFmtCode, missingFmtErr)
            assertTrue("requires --format" in missingFmtErr, missingFmtErr)

            var nlCode = -1
            val nlErr = captureStderr { nlCode = runCli(arrayOf("--format", "nl", "-")) }
            assertEquals(2, nlCode, nlErr)
            assertTrue("stdin" in nlErr, nlErr)
        } finally {
            System.setIn(previous)
        }
    }

    @Test
    fun `missing input file and missing ozn file exit two without stack traces`() {
        val tmpDir = System.getProperty("java.io.tmpdir")
        val missingPath = File(tmpDir, "klause-missing-${System.nanoTime()}.cnf").absolutePath
        var code = -1
        val err = captureStderr { code = runCli(arrayOf(missingPath)) }
        assertEquals(2, code, err)
        assertTrue("cannot open" in err, err)
        assertFalse("Exception" in err, err)

        val fzn = File.createTempFile("missing-ozn", ".fzn").apply {
            writeText("var 1..2: x :: output_var;\nsolve satisfy;\n")
            deleteOnExit()
        }
        val missingOzn = File(tmpDir, "klause-missing-${System.nanoTime()}.ozn").absolutePath
        var oznCode = -1
        val oznErr = captureStderr { oznCode = runCli(arrayOf("--ozn", missingOzn, fzn.absolutePath)) }
        assertEquals(2, oznCode, oznErr)
        assertTrue("cannot read" in oznErr, oznErr)
        assertFalse("Exception" in oznErr, oznErr)
    }

    @Test
    fun `solve help prints defaults for normal options`() {
        var code = -1
        val out = captureStdout { code = runCli(arrayOf("solve", "--help")) }

        assertEquals(0, code)
        for (expected in listOf(
            "default: auto-detect",
            "default: auto",
            "default: 1; unlimited with -a",
            "default: none",
            "default: 0",
            "default: 1",
            "default: off",
            "default: format-defined",
        )) {
            assertTrue(expected in out, "missing `$expected` in:\n$out")
        }
    }

    @Test
    fun `verbose logging uses the active format comment prefix`() {
        val smt = File.createTempFile("verbose-prefix", ".smt2").apply {
            writeText("(declare-const b Bool)(assert b)(check-sat)")
            deleteOnExit()
        }
        val smtErr = captureStderr {
            captureStdout { assertEquals(0, runCli(arrayOf("-v", smt.absolutePath))) }
        }
        assertTrue(smtErr.lines().any { it.startsWith("; ") }, smtErr)

        val cnf = File.createTempFile("verbose-prefix", ".cnf").apply {
            writeText("p cnf 1 1\n1 0\n")
            deleteOnExit()
        }
        val cnfErr = captureStderr {
            captureStdout { assertEquals(0, runCli(arrayOf("-v", cnf.absolutePath))) }
        }
        assertTrue(cnfErr.lines().any { it.startsWith("c ") }, cnfErr)
    }
}
