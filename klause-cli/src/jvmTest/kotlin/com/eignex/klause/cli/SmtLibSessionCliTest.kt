package com.eignex.klause.cli

import com.eignex.klause.cli.config.CliOptions
import com.eignex.klause.cli.config.RunContext
import com.eignex.klause.cli.mode.SmtLibMode
import com.eignex.klause.cli.stats.RunClock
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
import kotlin.time.Duration.Companion.milliseconds
import kotlin.time.TestTimeSource

class SmtLibSessionCliTest {
    @Test
    fun `each query should count its times from the answer before it`() {
        val source = sourceFile(".smt2", "(declare-const x Int) (assert (<= 2 x 5)) (check-sat) (check-sat)")
        // The start, then the end of the parse and the answer of each query.
        val clock = scriptedClock(0L, 10L, 15L, 21L, 40L)
        val context = RunContext(CliOptions(engine = "cp", parallel = 1, statistics = true), clock = clock)

        val text = captureStdout { SmtLibMode.newSession().runCommands(source.absolutePath, context) }

        val first = listOf("solveTime" to 5L, "parseTime" to 10L, "totalTime" to 15L)
        val second = listOf("solveTime" to 19L, "parseTime" to 6L, "totalTime" to 25L)
        assertEquals(first + second, printedTimes(text))
    }

    @Test
    fun `a time limit that passes while a script is read should end it as unknown with its time as parse time`() {
        val time = TestTimeSource()
        val context = RunContext(
            CliOptions(engine = "cp", parallel = 1, statistics = true, timeLimitMs = 10L), clock = RunClock(time),
        )
        val script = "(declare-const x Int) (assert (<= 2 x 5)) (check-sat)"

        val text = captureStdout {
            withStdin(script, onRead = { time += 25.milliseconds }) {
                SmtLibMode.newSession().runCommands("-", context)
            }
        }

        assertEquals("unknown", text.lines().first())
        assertEquals(listOf("solveTime" to 0L, "parseTime" to 25L, "totalTime" to 25L), printedTimes(text))
    }

    @Test
    fun `a check that needs the solver should not count the incremental check before it`() {
        val run = PolledRun(statistics = false)

        val times = printedTimes(
            run.output(
                "(declare-const x Int) (assert (> x 0)) (check-sat)" +
                    "(minimize x) (check-sat) (get-info :all-statistics)",
            ),
        )

        val total = times.single { it.first == "totalTime" }.second
        assertTrue(total in 1L..<run.lastReading, "total $total of ${run.lastReading}")
    }

    @Test
    fun `an incremental check should report its times`() {
        val source = sourceFile(
            ".smt2", "(declare-const x Int) (assert (> x 0)) (check-sat) (get-info :all-statistics)",
        )
        val context = RunContext(CliOptions(engine = "cp", parallel = 1), clock = scriptedClock(0L, 10L, 15L))

        val text = captureStdout { SmtLibMode.newSession().runCommands(source.absolutePath, context) }

        assertEquals(listOf("solveTime" to 5L, "parseTime" to 10L, "totalTime" to 15L), printedTimes(text))
    }

    @Test
    fun `a recursive check should count all its solver calls as solving`() {
        val source = sourceFile(
            ".smt2", "(define-fun-rec f ((p Bool)) Bool (f p)) (assert (f true)) (check-sat)",
        )
        val context = RunContext(
            CliOptions(engine = "cp", parallel = 1, statistics = true), clock = scriptedClock(0L, 10L, 50L),
        )

        val text = captureStdout { SmtLibMode.newSession().runCommands(source.absolutePath, context) }

        assertEquals(listOf("solveTime" to 40L, "parseTime" to 10L, "totalTime" to 50L), printedTimes(text))
    }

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
            val output = acceptedCli(source.absolutePath)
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
            val errors = captureStderr { acceptedCli("-v", "-e", "cp", source.absolutePath) }

            assertEquals("", errors)
            assertTrue("parsed" in destination.readText())
        } finally {
            source.delete()
            destination.delete()
        }
    }

    @Test
    fun `product checks should drop local bounds and assumptions before reconstructing the next model`() {
        val script = """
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
        """.trimIndent()

        val output = solveSource(".smt2", script, "-e", "cp")

        assertEquals(listOf("sat", "((x 2) (y 3))", "unsat", "sat", "((x 3) (y 2))", "sat", "((x 1) (y 6))"),
            output.trim().lines())
    }

    @Test
    fun `one script can query checked models across assertion stack changes`() {
        val script = """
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
        """.trimIndent()

        val output = solveSource(".smt2", script, "-e", "cp")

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
            val output = acceptedCli(source.absolutePath)

            assertEquals("\"last\"", output.trim())
            assertEquals("existing\n\"first\"\n", destination.readText())
        } finally {
            source.delete()
            destination.delete()
        }
    }

    @Test
    fun `unsat core isolates conflicting named arithmetic assertions`() {
        val script = """
            (set-option :produce-unsat-cores true)
            (declare-const x Int)
            (declare-const y Int)
            (assert (! (>= x 10) :named lo))
            (assert (! (>= y 0) :named unrelated))
            (assert (! (<= x 5) :named hi))
            (check-sat)
            (get-unsat-core)
        """.trimIndent()

        val output = solveSource(".smt2", script, "-e", "cp")

        assertEquals(listOf("unsat", "(lo hi)"), output.trim().lines())
    }

    @Test
    fun `unsat assumptions isolate conflicting query assumptions`() {
        val script = """
            (set-option :produce-unsat-assumptions true)
            (declare-const z Int)
            (assert (> z 0))
            (check-sat-assuming ((= z 5) (< z 0) (> z 1)))
            (get-unsat-assumptions)
        """.trimIndent()

        val output = solveSource(".smt2", script, "-e", "cp")

        assertEquals(listOf("unsat", "((< z 0))"), output.trim().lines())
    }

    @Test
    fun `get objectives returns the checked optimal objective value`() {
        val script = """
            (declare-const x Int)
            (assert (<= 2 x 5))
            (minimize x)
            (check-sat)
            (get-objectives)
        """.trimIndent()

        val output = solveSource(".smt2", script, "-e", "cp")
        val lines = output.trim().lines().filterNot { it.startsWith(";") }

        assertEquals(listOf("sat", "(objectives (x 2))"), lines)
    }

    @Test
    fun `get info all statistics returns a keyword value list after check sat`() {
        val script = """
            (declare-const x Int)
            (assert (<= 2 x 5))
            (check-sat)
            (get-info :all-statistics)
        """.trimIndent()

        val output = solveSource(".smt2", script, "-e", "cp")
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
            val output = acceptedCli("-e", "cp", source.absolutePath)

            assertEquals("sat", output.trim())
            assertTrue(diagnostics.readText().isNotBlank())
        } finally {
            source.delete()
            diagnostics.delete()
        }
    }

    @Test
    fun `reproducible resource limit stops search until disabled`() {
        val script = fourPigeonsInThreeHoles() + """
            (set-option :reproducible-resource-limit 1)
            (check-sat)
            (set-option :reproducible-resource-limit 0)
            (check-sat)
        """.trimIndent() + "\n"

        val output = solveSource(".smt2", script, "-e", "cp")
        val lines = output.trim().lines().filterNot { it.startsWith(";") }

        assertEquals(listOf("unknown", "unsat"), lines)
    }

    @Test
    fun `cli node limit bounds incremental smtlib session search`() {
        val script = fourPigeonsInThreeHoles() + "(check-sat)\n"

        val output = solveSource(".smt2", script, "-e", "cp", "--param", "node-limit=1")
        val lines = output.trim().lines().filterNot { it.startsWith(";") }

        assertEquals(listOf("unknown"), lines)
    }

    @Test
    fun `reproducible resource limit declines oversized bitvector lowering as unknown`() {
        val script = """
            (set-option :reproducible-resource-limit 100)
            (declare-const x (_ BitVec 1000000))
            (assert (= x x))
            (check-sat)
        """.trimIndent()

        val output = solveSource(".smt2", script, "-e", "cp")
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

    @Test
    fun `parallel single-query arithmetic scripts solve under default portfolio`() {
        val lia = """
            (set-option :produce-models true)
            (set-logic QF_LIA)
            (declare-const x Int)
            (declare-const y Int)
            (assert (= (+ x y) 10))
            (assert (= x 4))
            (check-sat)
            (get-value (x y))
        """.trimIndent()
        val lra = """
            (set-option :produce-models true)
            (set-logic QF_LRA)
            (declare-const r Real)
            (assert (= (* 2 r) 3))
            (check-sat)
            (get-value (r))
        """.trimIndent()
        val assuming = """
            (set-option :produce-models true)
            (set-logic QF_LIA)
            (declare-const x Int)
            (assert (>= x 0))
            (check-sat-assuming ((= x 7)))
            (get-value (x))
        """.trimIndent()

        assertEquals(listOf("sat", "((x 4) (y 6))"), solveSource(".smt2", lia, "-p", "2").trim().lines())
        assertEquals(listOf("sat", "((r (/ 3.0 2.0)))"), solveSource(".smt2", lra, "-p", "2").trim().lines())
        assertEquals(listOf("sat", "((x 7))"), solveSource(".smt2", assuming, "-p", "2").trim().lines())
    }

    @Test
    fun `parallel single-query uf datatype and array scripts solve under default portfolio`() {
        val uflia = """
            (set-logic QF_UFLIA)
            (declare-fun f (Int) Int)
            (declare-const a Int)
            (declare-const b Int)
            (assert (= a b))
            (assert (not (= (f a) (f b))))
            (check-sat)
        """.trimIndent()
        val dt = """
            (set-logic QF_DT)
            (declare-datatype Pair ((mk (fst Int) (snd Int))))
            (declare-const p Pair)
            (assert (= (fst p) 3))
            (assert (not (= p (mk 3 (snd p)))))
            (check-sat)
        """.trimIndent()
        val auflia = """
            (set-logic QF_AUFLIA)
            (declare-const a (Array Int Int))
            (declare-const i Int)
            (assert (not (= (select (store a i 5) i) 5)))
            (check-sat)
        """.trimIndent()

        assertEquals(listOf("unsat"), solveSource(".smt2", uflia, "-p", "2").trim().lines())
        assertEquals(listOf("unsat"), solveSource(".smt2", dt, "-p", "2").trim().lines())
        assertEquals(listOf("unsat"), solveSource(".smt2", auflia, "-p", "2").trim().lines())
    }

    @Test
    fun `parallel single-query script solves under explicit mixed and cp engines`() {
        val script = """
            (set-option :produce-models true)
            (set-logic QF_LIA)
            (declare-const x Int)
            (assert (= x 4))
            (check-sat)
            (get-value (x))
        """.trimIndent()

        assertEquals(listOf("sat", "((x 4))"), solveSource(".smt2", script, "-e", "mixed", "-p", "2").trim().lines())
        assertEquals(listOf("sat", "((x 4))"), solveSource(".smt2", script, "-e", "cp", "-p", "2").trim().lines())
    }

    @Test
    fun `parallel multi-query script preserves incremental session state`() {
        val multiQuery = """
            (set-option :produce-models true)
            (set-logic QF_LIA)
            (declare-const x Int)
            (assert (> x 0))
            (push 1)
            (assert (= x 3))
            (check-sat)
            (get-value (x))
            (pop 1)
            (check-sat-assuming ((< x 0)))
            (check-sat-assuming ((= x 5)))
            (get-value (x))
        """.trimIndent()

        assertEquals(
            listOf("sat", "((x 3))", "unsat", "sat", "((x 5))"),
            solveSource(".smt2", multiQuery, "-p", "2").trim().lines(),
        )
    }

    @Test
    fun `parallel unsat-core and unsat-assumption scripts stay incremental`() {
        val unsatCore = """
            (set-option :produce-unsat-cores true)
            (declare-const x Int)
            (declare-const y Int)
            (assert (! (>= x 10) :named lo))
            (assert (! (>= y 0) :named unrelated))
            (assert (! (<= x 5) :named hi))
            (check-sat)
            (get-unsat-core)
        """.trimIndent()
        val unsatAssumptions = """
            (set-option :produce-unsat-assumptions true)
            (declare-const z Int)
            (assert (> z 0))
            (check-sat-assuming ((= z 5) (< z 0) (> z 1)))
            (get-unsat-assumptions)
        """.trimIndent()

        assertEquals(listOf("unsat", "(lo hi)"), solveSource(".smt2", unsatCore, "-p", "2").trim().lines())
        assertEquals(listOf("unsat", "((< z 0))"), solveSource(".smt2", unsatAssumptions, "-p", "2").trim().lines())
    }

    @Test
    fun `parallel reproducible-resource-limit stays valid while cli reproducible rejects parallel lanes`() {
        val script = fourPigeonsInThreeHoles() + """
            (set-option :reproducible-resource-limit 1)
            (check-sat)
        """.trimIndent() + "\n"

        val output = solveSource(".smt2", script, "-p", "2")
        assertEquals(listOf("unknown"), output.trim().lines().filterNot { it.startsWith(";") })

        val singleQuery = sourceFile(".smt2", "(declare-const x Int)(assert (> x 0))(check-sat)")
        val err = refusedCli("--reproducible", "-p", "2", singleQuery.absolutePath)
        assertTrue("one core" in err, err)
    }

    @Test
    fun `parallel stdin remains interactive without blocking for eof`() {
        val result = runInteractiveSmtTranscript(
            listOf(
                InteractiveStep(
                    """
                    (declare-const x Int)
                    (assert (> x 10))
                    (check-sat)
                    """.trimIndent() + "\n",
                ) { assertEquals(listOf("sat"), it) },
                InteractiveStep(
                    """
                    (push 1)
                    (assert (< x 5))
                    (check-sat)
                    """.trimIndent() + "\n",
                ) { assertEquals(listOf("unsat"), it) },
                InteractiveStep("(pop 1)\n(check-sat)\n") {
                    assertEquals(listOf("sat"), it)
                },
                InteractiveStep("(exit)\n") {
                    assertEquals(emptyList(), it)
                },
            ),
            allowEof = false,
            extraArgs = listOf("-p", "2"),
        )

        assertEquals(0, result.exitCode)
        assertFalse(result.eofRequested)
    }

    @Test
    fun `parallel prescan preserves syntax errors and stops at exit`() {
        val malformed = sourceFile(
            ".smt2",
            """
            (echo "before")
            )
            """.trimIndent() + "\n",
        )
        val malformedLines = acceptedCli("-p", "2", malformed.absolutePath).trim().lines()

        assertEquals(2, malformedLines.size)
        assertEquals("\"before\"", malformedLines[0])
        assertTrue(malformedLines[1].startsWith("(error "), malformedLines[1])

        val trailingAfterExit = sourceFile(
            ".smt2",
            "(declare-const x Int)(assert (= x 1))(check-sat)(exit)\n)\n",
        )
        assertEquals(listOf("sat"), acceptedCli("-p", "2", trailingAfterExit.absolutePath).trim().lines())
    }

    // An unsatisfiable script without its query, ending in a line break.
    private fun fourPigeonsInThreeHoles(): String = buildString {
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
    }

    private data class InteractiveStep(val input: String, val checkFlushedReply: (List<String>) -> Unit)

    private data class InteractiveResult(val exitCode: Int, val eofRequested: Boolean)

    private fun runInteractiveSmtTranscript(
        steps: List<InteractiveStep>,
        allowEof: Boolean,
        extraArgs: List<String> = listOf("-e", "cp"),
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
            runCli((extraArgs + listOf("--format", "smtlib", "-")).toTypedArray())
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
