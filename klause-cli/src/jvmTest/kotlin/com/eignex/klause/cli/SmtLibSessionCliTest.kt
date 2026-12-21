package com.eignex.klause.cli

import java.io.File
import java.nio.file.Files
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue

class SmtLibSessionCliTest {
    @Test
    fun `an output channel open failure preserves stdout and command execution`() {
        val source = File.createTempFile("smt-channel-failure", ".smt2")
        val directory = Files.createTempDirectory("smt-channel").toFile()
        val destination = File(directory, "missing/out")
        source.writeText("""
            (set-option :regular-output-channel "${destination.absolutePath}")
            (echo "alive")
        """.trimIndent())

        try {
            val output = captureStdout { assertEquals(0, runCli(arrayOf(source.absolutePath))) }
            val lines = output.trim().lines()

            assertEquals(2, lines.size)
            assertTrue(lines[0].startsWith("(error "))
            assertTrue("cannot open output channel" in lines[0])
            assertEquals("\"alive\"", lines[1])
        } finally {
            source.delete()
            directory.delete()
        }
    }

    @Test
    fun `verbose solver diagnostics honor the selected file destination`() {
        val source = File.createTempFile("smt-verbose", ".smt2")
        val destination = File.createTempFile("smt-trace", ".txt")
        source.writeText("""
            (set-option :diagnostic-output-channel "${destination.absolutePath}")
            (declare-const p Bool)
            (assert p)
            (check-sat)
        """.trimIndent())

        try {
            val errors = captureStderr {
                captureStdout { assertEquals(0, runCli(arrayOf("-v", "-e", "cp", source.absolutePath))) }
            }

            assertEquals("", errors)
            assertTrue("parsed" in destination.readText())
        } finally {
            source.delete()
            destination.delete()
        }
    }

    @Test
    fun `one script can query checked models across assertion stack changes`() {
        val source = File.createTempFile("smt-session", ".smt2")
        source.writeText("""
            (set-option :produce-models true)
            (declare-const p Bool)
            (assert p)
            (check-sat)
            (get-value ((not p)))
            (push 1)
            (assert (not p))
            (check-sat)
            (pop 1)
            (check-sat)
            (get-value (p))
        """.trimIndent())

        val output = try {
            captureStdout { assertEquals(0, runCli(arrayOf("-e", "cp", source.absolutePath))) }
        } finally {
            source.delete()
        }

        assertEquals(listOf("sat", "(((not p) false))", "unsat", "sat", "((p true))"), output.trim().lines())
    }

    @Test
    fun `regular output destinations append and reset restores stdout`() {
        val source = File.createTempFile("smt-channels", ".smt2")
        val destination = File.createTempFile("smt-replies", ".txt")
        destination.writeText("existing\n")
        source.writeText("""
            (set-option :regular-output-channel "${destination.absolutePath}")
            (echo "first")
            (reset)
            (echo "last")
        """.trimIndent())

        try {
            val output = captureStdout { assertEquals(0, runCli(arrayOf(source.absolutePath))) }

            assertEquals("\"last\"", output.trim())
            assertEquals("existing\n\"first\"\n", destination.readText())
        } finally {
            source.delete()
            destination.delete()
        }
    }

    @Test
    fun `unsat core isolates conflicting named arithmetic assertions`() {
        val source = File.createTempFile("smt-unsat-core", ".smt2")
        source.writeText("""
            (set-option :produce-unsat-cores true)
            (declare-const x Int)
            (declare-const y Int)
            (assert (! (>= x 10) :named lo))
            (assert (! (>= y 0) :named unrelated))
            (assert (! (<= x 5) :named hi))
            (check-sat)
            (get-unsat-core)
        """.trimIndent())

        val output = try {
            captureStdout { assertEquals(0, runCli(arrayOf("-e", "cp", source.absolutePath))) }
        } finally {
            source.delete()
        }

        assertEquals(listOf("unsat", "(lo hi)"), output.trim().lines())
    }

    @Test
    fun `unsat assumptions isolate conflicting query assumptions`() {
        val source = File.createTempFile("smt-unsat-assumptions", ".smt2")
        source.writeText("""
            (set-option :produce-unsat-assumptions true)
            (declare-const z Int)
            (assert (> z 0))
            (check-sat-assuming ((= z 5) (< z 0) (> z 1)))
            (get-unsat-assumptions)
        """.trimIndent())

        val output = try {
            captureStdout { assertEquals(0, runCli(arrayOf("-e", "cp", source.absolutePath))) }
        } finally {
            source.delete()
        }

        assertEquals(listOf("unsat", "((< z 0))"), output.trim().lines())
    }

    @Test
    fun `get objectives returns the checked optimal objective value`() {
        val source = File.createTempFile("smt-objectives", ".smt2")
        source.writeText("""
            (declare-const x Int)
            (assert (<= 2 x 5))
            (minimize x)
            (check-sat)
            (get-objectives)
        """.trimIndent())

        val output = try {
            captureStdout { assertEquals(0, runCli(arrayOf("-e", "cp", source.absolutePath))) }
        } finally {
            source.delete()
        }
        val lines = output.trim().lines().filterNot { it.startsWith(";") }

        assertEquals(listOf("sat", "(objectives (x 2))"), lines)
    }

    @Test
    fun `get info all statistics returns a keyword value list after check sat`() {
        val source = File.createTempFile("smt-stats", ".smt2")
        source.writeText("""
            (declare-const x Int)
            (assert (<= 2 x 5))
            (check-sat)
            (get-info :all-statistics)
        """.trimIndent())

        val output = try {
            captureStdout { assertEquals(0, runCli(arrayOf("-e", "cp", source.absolutePath))) }
        } finally {
            source.delete()
        }
        val lines = output.trim().lines()

        assertEquals("sat", lines[0])
        assertTrue(lines[1].startsWith("(:"))
        assertTrue(lines[1].endsWith(")"))
    }

    @Test
    fun `verbosity option enables diagnostics on the selected diagnostic channel`() {
        val source = File.createTempFile("smt-verbosity", ".smt2")
        val diagnostics = File.createTempFile("smt-diag", ".txt")
        source.writeText("""
            (set-option :verbosity 1)
            (set-option :diagnostic-output-channel "${diagnostics.absolutePath}")
            (declare-const p Bool)
            (assert p)
            (check-sat)
        """.trimIndent())

        try {
            val output = captureStdout { assertEquals(0, runCli(arrayOf("-e", "cp", source.absolutePath))) }

            assertEquals("sat", output.trim())
            assertTrue(diagnostics.readText().isNotBlank())
        } finally {
            source.delete()
            diagnostics.delete()
        }
    }

    @Test
    fun `random seed option configures the session query`() {
        val source = File.createTempFile("smt-seed", ".smt2")
        source.writeText("""
            (set-option :random-seed 11)
            (declare-const x Int)
            (assert (<= 2 x 5))
            (check-sat)
        """.trimIndent())

        val output = try {
            captureStdout { assertEquals(0, runCli(arrayOf("-e", "cp", source.absolutePath))) }
        } finally {
            source.delete()
        }

        assertEquals("sat", output.trim())
    }

    @Test
    fun `reproducible resource limit option runs bounded checks deterministically`() {
        val source = File.createTempFile("smt-reproducible", ".smt2")
        source.writeText("""
            (set-option :reproducible-resource-limit 500)
            (declare-const x Int)
            (assert (<= 2 x 5))
            (check-sat)
        """.trimIndent())

        val output = try {
            captureStdout { assertEquals(0, runCli(arrayOf("-e", "cp", source.absolutePath))) }
        } finally {
            source.delete()
        }

        assertEquals("sat", output.trim())
    }
}
