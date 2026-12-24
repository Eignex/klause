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
        val out = acceptedCli("--version")

        assertTrue(BuildInfo.versionLine() in out, out)
    }

    @Test
    fun `empty arguments print usage to stderr and exit two`() {
        val err = refusedCli()

        assertTrue("Usage: klause" in err, err)
    }

    @Test
    fun `params subcommand lists grouped parameters with descriptions and filters by category or substring`() {
        val full = acceptedCli("params")
        assertTrue("node-limit" in full, full)
        assertTrue("KLAUSE_ENGINE" in full, full)
        assertTrue("Backtrack / CP-SAT" in full, full)
        assertTrue("vsids" in full, full)
        assertTrue("(default: min-bound-support)" in full, full)

        val filtered = acceptedCli("params", "luby")
        assertTrue("luby" in filtered, filtered)
        assertTrue("(default: per-arm)" in filtered, filtered)
        assertTrue("Luby restart sequence base unit" in filtered, filtered)
        assertFalse("KLAUSE_ENGINE" in filtered, filtered)

        val presolveOnly = acceptedCli("params", "--category", "presolve")
        assertTrue("presolve-max-rounds" in presolveOnly, presolveOnly)
        assertTrue("(default: markowitz)" in presolveOnly, presolveOnly)
        assertFalse("luby" in presolveOnly, presolveOnly)

        val badErr = refusedCli("params", "--category", "bogus")
        assertTrue("--category" in badErr, badErr)
    }

    @Test
    fun `formats subcommand lists all formats including lp and nl`() {
        val out = acceptedCli("formats")

        for (format in listOf("minizinc", "xcsp3", "smtlib", "dimacs", "opb", "wcnf", "mps", "lp", "nl")) {
            assertTrue(format in out, "missing $format:\n$out")
        }
    }

    @Test
    fun `completions subcommand generates scripts for bash zsh and fish`() {
        for (shell in listOf("bash", "zsh", "fish")) {
            val out = acceptedCli("completions", shell)

            assertTrue("klause" in out, "$shell:\n$out")
        }
    }

    @Test
    fun `solve rejects unknown flags with exit code two`() {
        val cnf = sourceFile(".cnf", "p cnf 1 1\n1 0\n")
        val err = refusedCli("--bogus-flag", cnf.absolutePath)

        assertTrue("--bogus-flag" in err, err)
    }

    @Test
    fun `later engine flag overrides earlier engine flag for wrapper compatibility`() {
        val opts = parseSolveOptions(arrayOf("-e", "ls", "-e", "cp"))
        assertEquals("cp", opts.engine)
    }

    @Test
    fun `solve rejects unrecognized extensions without format and accepts explicit format`() {
        val unknown = sourceFile(".unknown", "var 1..2: x :: output_var;\nsolve satisfy;\n")
        val solveErr = refusedCli(unknown.absolutePath)
        assertTrue("unrecognized file extension" in solveErr, solveErr)

        val explicitOut = acceptedCli("--format", "minizinc", unknown.absolutePath)
        assertTrue("x = " in explicitOut, explicitOut)
    }

    @Test
    fun `flatzinc specific flags are rejected for non minizinc formats`() {
        val cnf = sourceFile(".cnf", "p cnf 1 1\n1 0\n")
        for (args in listOf(
            arrayOf("--output-objective", cnf.absolutePath),
            arrayOf("--output-complete-assignment", cnf.absolutePath),
            arrayOf("--ozn", "model.ozn", cnf.absolutePath),
        )) {
            val err = refusedCli(*args)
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
            val out = acceptedCli("--format", "dimacs", "-")
            assertTrue("s SATISFIABLE" in out, out)

            val missingFmtErr = refusedCli("-")
            assertTrue("requires --format" in missingFmtErr, missingFmtErr)

            val nlErr = refusedCli("--format", "nl", "-")
            assertTrue("stdin" in nlErr, nlErr)
        } finally {
            System.setIn(previous)
        }
    }

    @Test
    fun `missing input file and missing ozn file exit two without stack traces`() {
        val tmpDir = System.getProperty("java.io.tmpdir")
        val missingPath = File(tmpDir, "klause-missing-${System.nanoTime()}.cnf").absolutePath
        val err = refusedCli(missingPath)
        assertTrue("cannot open" in err, err)
        assertFalse("Exception" in err, err)

        val fzn = sourceFile(".fzn", "var 1..2: x :: output_var;\nsolve satisfy;\n")
        val missingOzn = File(tmpDir, "klause-missing-${System.nanoTime()}.ozn").absolutePath
        val oznErr = refusedCli("--ozn", missingOzn, fzn.absolutePath)
        assertTrue("cannot read" in oznErr, oznErr)
        assertFalse("Exception" in oznErr, oznErr)
    }

    @Test
    fun `solve help prints defaults for normal options`() {
        val out = acceptedCli("solve", "--help")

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
        val smt = sourceFile(".smt2", "(declare-const b Bool)(assert b)(check-sat)")
        val smtErr = captureStderr { acceptedCli("-v", smt.absolutePath) }
        assertTrue(smtErr.lines().any { it.startsWith("; ") }, smtErr)

        val cnf = sourceFile(".cnf", "p cnf 1 1\n1 0\n")
        val cnfErr = captureStderr { acceptedCli("-v", cnf.absolutePath) }
        assertTrue(cnfErr.lines().any { it.startsWith("c ") }, cnfErr)
    }
}
