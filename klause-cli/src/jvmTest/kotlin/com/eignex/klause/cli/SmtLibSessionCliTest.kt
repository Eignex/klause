package com.eignex.klause.cli

import java.io.BufferedOutputStream
import java.io.ByteArrayOutputStream
import java.io.File
import java.io.InputStream
import java.io.PrintStream
import java.nio.file.Files
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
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
    fun `product checks should drop local bounds and assumptions before reconstructing the next model`() {
        val source = File.createTempFile("smt-products", ".smt2")
        source.writeText("""
            (set-option :produce-models true)
            (declare-const x Int)
            (declare-const y Int)
            (assert (= (* x y) 6))
            (push 1)
            (assert (<= 1 x 2))
            (assert (= y (+ x 1)))
            (check-sat)
            (get-value (x y))
            (check-sat-assuming ((= x 3)))
            (pop 1)
            (check-sat-assuming ((= x 3) (= y 2)))
            (get-value (x y))
            (check-sat-assuming ((= x 1) (= y 6)))
            (get-value (x y))
        """.trimIndent())

        val output = try {
            captureStdout { assertEquals(0, runCli(arrayOf("-e", "cp", source.absolutePath))) }
        } finally {
            source.delete()
        }

        assertEquals(listOf("sat", "((x 2) (y 3))", "unsat", "sat", "((x 3) (y 2))", "sat", "((x 1) (y 6))"),
            output.trim().lines())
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
    fun `reproducible resource limit stops search until disabled`() {
        val source = File.createTempFile("smt-reproducible-limit", ".smt2")
        val script = buildString {
            for (pigeon in 0 until 4) {
                for (hole in 0 until 3) {
                    appendLine("(declare-const p_${pigeon}_$hole Bool)")
                }
            }
            for (pigeon in 0 until 4) {
                appendLine("(assert (or p_${pigeon}_0 p_${pigeon}_1 p_${pigeon}_2))")
            }
            for (hole in 0 until 3) {
                for (first in 0 until 4) {
                    for (second in first + 1 until 4) {
                        appendLine("(assert (or (not p_${first}_$hole) (not p_${second}_$hole)))")
                    }
                }
            }
            appendLine("(set-option :reproducible-resource-limit 1)")
            appendLine("(check-sat)")
            appendLine("(set-option :reproducible-resource-limit 0)")
            appendLine("(check-sat)")
        }
        source.writeText(script)

        val output = try {
            captureStdout { assertEquals(0, runCli(arrayOf("-e", "cp", source.absolutePath))) }
        } finally {
            source.delete()
        }
        val lines = output.trim().lines().filterNot { it.startsWith(";") }

        assertEquals(listOf("unknown", "unsat"), lines)
    }

    @Test
    fun `cli node limit bounds incremental smtlib session search`() {
        val source = File.createTempFile("smt-cli-node-limit", ".smt2")
        val script = buildString {
            for (pigeon in 0 until 4) {
                for (hole in 0 until 3) {
                    appendLine("(declare-const p_${pigeon}_$hole Bool)")
                }
            }
            for (pigeon in 0 until 4) {
                appendLine("(assert (or p_${pigeon}_0 p_${pigeon}_1 p_${pigeon}_2))")
            }
            for (hole in 0 until 3) {
                for (first in 0 until 4) {
                    for (second in first + 1 until 4) {
                        appendLine("(assert (or (not p_${first}_$hole) (not p_${second}_$hole)))")
                    }
                }
            }
            appendLine("(check-sat)")
        }
        source.writeText(script)

        val output = try {
            captureStdout {
                assertEquals(0, runCli(arrayOf("-e", "cp", "--param", "node-limit=1", source.absolutePath)))
            }
        } finally {
            source.delete()
        }
        val lines = output.trim().lines().filterNot { it.startsWith(";") }

        assertEquals(listOf("unknown"), lines)
    }

    @Test
    fun `reproducible resource limit declines oversized bitvector lowering as unknown`() {
        val source = File.createTempFile("smt-bv-rlimit", ".smt2")
        source.writeText(
            """
            (set-option :reproducible-resource-limit 100)
            (declare-const x (_ BitVec 1000000))
            (assert (= x x))
            (check-sat)
            """.trimIndent(),
        )

        val output = try {
            captureStdout { assertEquals(0, runCli(arrayOf("-e", "cp", source.absolutePath))) }
        } finally {
            source.delete()
        }
        val lines = output.trim().lines().filterNot { it.startsWith(";") }

        assertEquals(listOf("unknown"), lines)
    }

    @Test
    fun `interactive smtlib stdin answers commands over an open pipe and exits on exit`() {
        val result = runInteractiveSmtTranscript(
            listOf(
                InteractiveStep(
                    """
                    (declare-const x Int)
                    (assert (> x 10))
                    (check-sat)
                    """.trimIndent() + "\n",
                ) { assertEquals(listOf("sat"), it) },
                InteractiveStep("(push 1)\n(assert\n") { assertEquals(emptyList(), it) },
                InteractiveStep("  (< x 5))\n(check-sat)\n") { assertEquals(listOf("unsat"), it) },
                InteractiveStep("(pop 1)\n(check-sat)\n") { assertEquals(listOf("sat"), it) },
                InteractiveStep("(exit)\n") { assertEquals(emptyList(), it) },
            ),
            allowEof = false,
        )

        assertEquals(0, result.exitCode)
        assertFalse(result.eofRequested)
    }

    @Test
    fun `interactive smtlib stdin handles commands without trailing newlines errors and eof`() {
        val result = runInteractiveSmtTranscript(
            listOf(
                InteractiveStep("(declare-const x Int)(assert (> x 10))(check-sat)") {
                    assertEquals(listOf("sat"), it)
                },
                InteractiveStep("(pop 1)") { lines ->
                    assertEquals(1, lines.size)
                    assertTrue(lines.single().startsWith("(error "))
                },
                InteractiveStep("(check-sat)") { assertEquals(listOf("sat"), it) },
            ),
            allowEof = true,
        )

        assertEquals(0, result.exitCode)
        assertTrue(result.eofRequested)
    }

    private data class InteractiveStep(val input: String, val checkFlushedReply: (List<String>) -> Unit)

    private data class InteractiveResult(val exitCode: Int, val eofRequested: Boolean)

    private fun runInteractiveSmtTranscript(
        steps: List<InteractiveStep>,
        allowEof: Boolean,
    ): InteractiveResult {
        val previousIn = System.`in`
        val previousOut = System.out
        val flushedOutput = ByteArrayOutputStream()
        // BufferedOutputStream withholds replies until flushStandardOutput() explicitly flushes stdout.
        val capturedOut = PrintStream(BufferedOutputStream(flushedOutput, 8 * 1024), false, Charsets.UTF_8)
        var stepIndex = 0
        var eofRequested = false
        fun drainFlushedLines(): List<String> {
            val text = flushedOutput.toString(Charsets.UTF_8)
            flushedOutput.reset()
            return text.lines().filter { it.isNotEmpty() }
        }
        val scriptedStdin = object : InputStream() {
            private var current = ByteArray(0)
            private var offset = 0

            override fun read(): Int {
                val single = ByteArray(1)
                val count = read(single, 0, 1)
                return if (count < 0) -1 else single[0].toInt() and 0xFF
            }

            override fun read(b: ByteArray, off: Int, len: Int): Int {
                if (len == 0) return 0
                if (offset >= current.size) {
                    if (stepIndex > 0) {
                        steps[stepIndex - 1].checkFlushedReply(drainFlushedLines())
                    }
                    if (stepIndex >= steps.size) {
                        if (!allowEof) {
                            throw AssertionError("CLI read past the final command instead of exiting with stdin open")
                        }
                        eofRequested = true
                        return -1
                    }
                    current = steps[stepIndex++].input.encodeToByteArray()
                    offset = 0
                }
                val count = minOf(len, current.size - offset)
                current.copyInto(b, off, offset, offset + count)
                offset += count
                return count
            }
        }
        System.setIn(scriptedStdin)
        System.setOut(capturedOut)
        val exitCode = try {
            runCli(arrayOf("-e", "cp", "--format", "smtlib", "-"))
        } finally {
            System.setIn(previousIn)
            System.setOut(previousOut)
        }
        assertEquals(steps.size, stepIndex)
        if (!allowEof) {
            steps.last().checkFlushedReply(drainFlushedLines())
        }
        return InteractiveResult(exitCode, eofRequested)
    }
}
