package com.eignex.klause.bench.metric

import com.eignex.klause.bench.catalog.Category
import com.eignex.klause.bench.catalog.Expected
import com.eignex.klause.bench.catalog.Format
import com.eignex.klause.bench.catalog.ProblemRef
import com.eignex.klause.bench.catalog.ProblemSource
import com.eignex.klause.bench.runner.Budget
import com.eignex.klause.bench.runner.ResolvedProblem
import com.eignex.klause.bench.source.CorpusFiles
import com.eignex.klause.bench.source.SourceStaging
import com.github.luben.zstd.ZstdOutputStreamNoFinalizer
import org.junit.jupiter.api.BeforeAll
import org.junit.jupiter.api.io.TempDir
import org.junit.jupiter.params.ParameterizedTest
import org.junit.jupiter.params.provider.CsvSource
import org.junit.jupiter.params.provider.ValueSource
import java.io.ByteArrayOutputStream
import java.io.File
import java.nio.file.Files
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class SolverInvocationTest {
    companion object {
        @BeforeAll
        @JvmStatic
        fun initializeCodec() {
            ZstdOutputStreamNoFinalizer(ByteArrayOutputStream(), 1).use { it.write(ByteArray(0)) }
        }
    }

    @ParameterizedTest
    @CsvSource("auto,true,true", "auto,false,false", "true,true,true", "true,false,true",
        "false,true,false", "false,false,false")
    fun `explicit verbosity should control logging without changing solver parameters`(
        requested: String,
        companion: Boolean,
        expectedVerbose: Boolean,
    ) {
        val parameters = if (companion) listOf("portfolio-progress=true", "core-early=true")
        else emptyList()
        val settings = SolverInvocation.Settings(params = parameters,
            verbose = requested.takeUnless { it == "auto" }?.toBooleanStrict())

        val command = solverCommand(settings)

        assertEquals(expectedVerbose, "-v" in command)
        assertEquals(parameters, command.windowed(2).filter { it.first() == "--param" }.map { it.last() })
    }

    @ParameterizedTest
    @CsvSource(
        "source-absolute-tolerance,0", "source-relative-tolerance,1/1000000", "source-tolerance-envelope,true",
        "source-absolute-optimality-tolerance,1e-7", "source-relative-optimality-tolerance,1e-4",
        "source-infinite-bound,1e20", "source-small-coefficient,1e-16", "source-large-coefficient,1e100",
        "unbounded-real-lo,-1000", "unbounded-real-hi,1000",
    )
    fun `numerical source options should be passed as source flags`(name: String, value: String) {
        val command = solverCommand(SolverInvocation.Settings(params = listOf("$name=$value")))

        assertEquals(listOf("--$name", value), command.takeLast(2))
    }

    private fun satisfied(vararg attribution: Attribution) = SolverInvocation.Result(
        true, null, null, proven = false, stats = emptyMap(), attribution = attribution.toList(),
        stdout = SolverOutput.Text("sat"), command = "cli",
    )

    private fun solverCommand(settings: SolverInvocation.Settings): List<String> {
        val root = Files.createTempDirectory("solver-command").toFile()
        try {
            val executable = root.resolve("klause-cli").apply {
                writeText("fixture")
                setExecutable(true)
            }
            val source = root.resolve("source.cnf")
            val ref = ProblemRef("source", Format.DIMACS, ProblemSource.Prepared(source), Category.CSP,
                Expected.Unknown)
            val entry = ResolvedProblem(ref, lazy { error("command construction must not parse the source") })
            return SolverInvocation.klauseCommand(entry, settings, Budget(1000), false, source, executable)
        } finally {
            root.deleteRecursively()
        }
    }

    @ParameterizedTest
    @ValueSource(strings = ["cache", "temporary"])
    fun `compressed input reaches the solver as original bytes and is retired afterwards`(
        target: String,
        @TempDir root: File,
    ) {
        val body = "p cnf 2 1\n1 -2 0\n"
        val packed = File(root, "input.cnf.zst")
        ZstdOutputStreamNoFinalizer(packed.outputStream(), 1).use { it.write(body.toByteArray()) }
        var staged: File? = null

        val staging = SourceStaging.parse(target)
        val result = SolverInvocation.withSourceInput(packed, Budget(10_000), staging = staging) {
                plain,
                remaining,
            ->
            staged = plain
            assertEquals(body, plain.readText())
            assertEquals(staging.directory.canonicalFile, plain.parentFile.parentFile.canonicalFile)
            assertTrue(remaining.timeoutMillis in 1..10_000)
            SolverInvocation.Result(true, null, 2L, proven = false,
                stats = emptyMap(), stdout = SolverOutput.Text("sat"), command = plain.path, elapsedMs = 3L)
        }

        assertFalse(assertNotNull(staged).exists())
        assertEquals(body, CorpusFiles.readText(packed))
        assertEquals(3L, result.elapsedMs)
        assertEquals(2L, result.timeToBestMs)
        assertTrue(listOf("sourceDecodeMs", "sourceCleanupMs", "sourceCliMs", "sourceInvocationMs")
            .all { it in result.stats })
    }

    @Test
    fun `source preparation stops at its containing deadline before invoking the solver`(@TempDir root: File) {
        val packed = File(root, "input.cnf.zst")
        ZstdOutputStreamNoFinalizer(packed.outputStream(), 1).use { it.write(ByteArray(32 * 1024)) }
        var ticks = 0L

        val result = SolverInvocation.withSourceInput(packed, Budget(5), nanoTime = { ticks++ * 1_000_000 }) {
                _,
                _,
            ->
            error("deadline exhausted")
        }

        assertNull(result.feasible)
        assertEquals("true", result.stats["sourcePreparationBudgetExhausted"])
        assertEquals("0", result.stats["sourceCliMs"])
        assertTrue(requireNotNull(result.stats["sourceDecodeMs"]).toLong() >= 5L)
        assertTrue(requireNotNull(result.stats["sourceInvocationMs"]).toLong() >= 5L)
    }

    @Test
    fun `failed invocations retain source timings and partial solver output`(@TempDir root: File) {
        val packed = File(root, "input.cnf.zst")
        ZstdOutputStreamNoFinalizer(packed.outputStream(), 1).use { it.write("p cnf 0 0\n".toByteArray()) }
        var staged: File? = null

        val failure = assertFailsWith<SolverInvocation.Failure> {
            SolverInvocation.withSourceInput(packed, Budget(10_000)) { plain, _ ->
                staged = plain
                throw SolverInvocation.Failure(
                    SolverInvocation.Result(null, null, null, proven = false, stats = mapOf("exit" to "2"),
                        stdout = SolverOutput.Text("partial"), command = "cli", elapsedMs = 3),
                    "failed",
                )
            }
        }

        assertFalse(assertNotNull(staged).exists())
        assertEquals(SolverOutput.Text("partial"), failure.result.stdout)
        assertEquals("2", failure.result.stats["exit"])
        assertEquals(3L, failure.result.elapsedMs)
        assertTrue(listOf("sourceDecodeMs", "sourceCleanupMs", "sourceCliMs", "sourceInvocationMs")
            .all { it in failure.result.stats })
    }

    @ParameterizedTest
    @ValueSource(strings = ["cache", "cli"])
    fun `cancelled preparation retains timings without a solver verdict`(target: String) {
        try {
            Thread.currentThread().interrupt()

            val failure = assertFailsWith<SolverInvocation.Failure> {
                SolverInvocation.withSourceInput(File("missing.cnf.zst"), Budget(10_000),
                    staging = SourceStaging.parse(target), decoderIdentity = { error("cancelled identity") }) { _, _ ->
                    error("cancelled source")
                }
            }

            assertNull(failure.result.feasible)
            assertFalse(failure.result.proven)
            assertEquals("0", failure.result.stats["sourceCliMs"])
            assertTrue("sourceInvocationMs" in failure.result.stats)
            assertTrue(Thread.currentThread().isInterrupted)
        } finally {
            Thread.interrupted()
        }
    }

    @Test
    fun `CLI delivery passes the original archive and charges decoder identity to preparation`() {
        val packed = File("original.cnf.zst")
        var nanos = 0L

        val result = SolverInvocation.withSourceInput(packed, Budget(1000), nanoTime = { nanos },
            staging = SourceStaging.CLI, decoderIdentity = { checkActive ->
                nanos = 3_000_000
                checkActive()
                mapOf("sourceDecoderSha256" to "identity")
            }) { input, remaining ->
            assertEquals(packed, input)
            assertEquals(997L, remaining.timeoutMillis)
            nanos += 12_000_000
            SolverInvocation.Result(null, null, null, proven = false,
                stats = emptyMap(), stdout = SolverOutput.Text("unknown"), command = "cli", elapsedMs = 10)
        }

        assertEquals("cli", result.stats["sourceStaging"])
        assertEquals("", result.stats["sourceStagingDirectory"])
        assertEquals("identity", result.stats["sourceDecoderSha256"])
        assertEquals("cli-frontend", result.stats["sourceDecodeLocation"])
        assertNull(result.stats["sourceDecodeMs"])
        assertEquals("3", result.stats["sourcePreparationMs"])
        assertEquals("0", result.stats["sourceCleanupMs"])
        assertEquals("12", result.stats["sourceCliMs"])
        assertEquals("15", result.stats["sourceInvocationMs"])
    }

    @Test
    fun `preparation sampling spends the remaining CLI allowance`() {
        var nanos = 0L
        var reads = 0

        val result = SolverInvocation.withSourceInput(File("input.cnf"), Budget(1000), nanoTime = { nanos },
            observeHarness = {
                SourceHarnessObservation {
                    reads++
                    if (reads == 2) nanos += 2_000_000
                    SourceHarnessCounters(nanos, threadId = 1)
                }
            },
        ) { _, remaining ->
            assertEquals(998L, remaining.timeoutMillis)
            satisfied()
        }

        assertEquals("2", result.stats["sourcePreparationMs"])
        assertEquals("2", result.stats["sourcePreparationThreadCpuMs"])
    }

    @Test
    fun `plain inputs retain the whole source invocation cost`() {
        var nanos = 0L

        val result = SolverInvocation.withSourceInput(File("input.cnf"), Budget(1000), nanoTime = { nanos }) { _, _ ->
            nanos = 12_000_000
            SolverInvocation.Result(true, null, null, proven = false,
                stats = emptyMap(), stdout = SolverOutput.Text("sat"), command = "cli", elapsedMs = 10)
        }

        assertEquals("0", result.stats["sourceDecodeMs"])
        assertEquals("0", result.stats["sourceCleanupMs"])
        assertEquals("12", result.stats["sourceCliMs"])
        assertEquals("12", result.stats["sourceInvocationMs"])
        assertEquals(10L, result.elapsedMs)
    }

    @ParameterizedTest
    @ValueSource(booleans = [false, true])
    fun `successful stderr should remain separate from solver output`(carriageReturn: Boolean) {
        val ending = if (carriageReturn) "\\r\\n" else "\\n"

        val result = SolverInvocation.invoke(
            listOf("sh", "-c", "printf '%s$ending' 'prepared model' >&2; printf '%s\\n' '----------'"),
            SolverInvocation.Dialect.MINIZINC,
        )

        assertEquals("prepared model\n", result.stderr)
        assertTrue(result.stderrComplete)
        assertEquals(SolverOutput.Text("----------\n"), result.stdout)
        assertEquals(true, result.feasible)
    }

    @Test
    fun `attribution arrival should be measured on the subprocess clock`() {
        val r = SolverInvocation.invoke(
            listOf("sh", "-c", "echo '%%%klause-arm: label=bt objective=7 time=123456'; echo '----------'"),
            SolverInvocation.Dialect.MINIZINC,
        )

        val improvement = r.attribution.single()
        assertEquals(123456L, improvement.elapsedMs)
        assertTrue(assertNotNull(improvement.processElapsedMs) in 0..assertNotNull(r.elapsedMs))
    }

    @Test
    fun `a missing klause dist should be reported as a defect naming the install task`() {
        val defect = SolverInvocation.klauseCliDefect(File("does-not-exist/klause-cli"))
        assertNotNull(defect)
        assertTrue("installJvmDist" in defect, defect)
    }

    @Test
    fun `a klause dist that cannot start should be reported as a defect`() {
        assertNotNull(SolverInvocation.klauseCliDefect(File("/usr/bin/false")))
    }

    @Test
    fun `a klause dist that answers version should not be a defect`() {
        assertNull(SolverInvocation.klauseCliDefect(File("/usr/bin/true")))
    }

    @ParameterizedTest
    @ValueSource(strings = ["", "-Xmx3g -XX:+UseSerialGC -XX:ActiveProcessorCount=1"])
    fun `version preflight should leave solve recording options private to the solve`(preflight: String) {
        val solve = "-Xmx3g -XX:StartFlightRecording=filename=solve.jfr -XX:LogFile=solve.xml"
        val environment = mapOf(
            "KLAUSE_CLI_OPTS" to solve,
            "KLAUSE_CLI_PREFLIGHT_OPTS" to preflight,
            "JAVA_HOME" to "/runtime",
        )

        val command = SolverInvocation.cliVersionCommand(File("/installed/klause-cli"), environment)

        assertEquals(listOf("/installed/klause-cli", "--version"), command.command())
        assertEquals(preflight, command.environment()["KLAUSE_CLI_OPTS"])
        assertEquals("/runtime", command.environment()["JAVA_HOME"])
        assertEquals(solve, environment["KLAUSE_CLI_OPTS"])
    }

    @Test
    fun `version preflight should retain ordinary options without an explicit override`() {
        val environment = mapOf("KLAUSE_CLI_OPTS" to "-Xmx64m", "JAVA_HOME" to "/runtime")

        val command = SolverInvocation.cliVersionCommand(File("/installed/klause-cli"), environment)

        assertEquals(environment, command.environment())
    }

    @Test
    fun `subprocess exit codes should remain visible after verdict publication`() {
        for (dialect in SolverInvocation.Dialect.entries) {
            val verdict = when (dialect) {
                SolverInvocation.Dialect.MINIZINC -> "----------"
                SolverInvocation.Dialect.PB_COMPETITION -> "s SATISFIABLE"
                SolverInvocation.Dialect.SMT_LIB -> "sat"
            }
            for (exit in listOf(0, 7)) {
                val result = SolverInvocation.invoke(
                    listOf("sh", "-c", "printf '%s\\n' '$verdict'; exit $exit"),
                    dialect,
                )

                assertEquals(exit.toString(), result.stats["exit"])
            }
        }
    }

    @Test
    fun `a declined model should be undecided rather than a failed run`() {
        val r = SolverInvocation.invoke(
            listOf(
                "sh",
                "-c",
                "echo 'klause MPS: optimization over a continuous objective is unsupported' >&2; exit 2",
            ),
            SolverInvocation.Dialect.PB_COMPETITION,
        )

        assertNull(r.feasible)
        assertEquals("MPS: optimization over a continuous objective is unsupported", r.stats["unsupported"])
    }

    @Test
    fun `subprocess completion should retain the earlier incumbent timestamp`() {
        val r = SolverInvocation.invoke(
            listOf("sh", "-c", "echo '----------'; sleep 0.02; echo '=========='"),
            SolverInvocation.Dialect.MINIZINC,
        )

        assertTrue(assertNotNull(r.elapsedMs) > assertNotNull(r.timeToBestMs))
        assertEquals(r.timeToBestMs, r.timeToFirstFeasibleMs)
    }

    @Test
    fun `a crash that also printed a refusal line should still raise`() {
        assertFailsWith<IllegalStateException> {
            SolverInvocation.invoke(
                listOf(
                    "sh",
                    "-c",
                    "echo 'klause MPS: nope' >&2; echo 'java.lang.IllegalStateException: boom' >&2; exit 1",
                ),
                SolverInvocation.Dialect.PB_COMPETITION,
            )
        }
    }

    @Test
    fun `a subprocess that fails without being killed should still raise`() {
        assertFailsWith<IllegalStateException> {
            SolverInvocation.invoke(listOf("false"), SolverInvocation.Dialect.MINIZINC)
        }
    }

    @Test
    fun `arm telemetry should parse exact and continuous objective channels`() {
        val r = SolverInvocation.invoke(
            listOf(
                "sh",
                "-c",
                "printf '%s\\n' " +
                    "'%%%klause-arm: label=integer objective=9007199254740993 time=10' " +
                    "'%%%klause-arm: label=continuous objective=0 continuousObjective=60.0 time=20' " +
                    "'%%%klause-arm: label=mixed-min objective=-3 continuousObjective=-63.5 time=30' " +
                    "'%%%klause-arm: label=mixed-max objective=3 continuousObjective=63.5 time=40' " +
                    "'%%%klause-arm: label=source objective=-27021597764222978/3 time=50' " +
                    "'%%%klause-arm: label=invalid objective=1/0 time=60'",
            ),
            SolverInvocation.Dialect.PB_COMPETITION,
        )

        assertEquals("9007199254740993", r.attribution[0].exactObjective)
        assertNull(r.attribution[0].continuousObjective)
        assertEquals("0", r.attribution[1].exactObjective)
        assertEquals(60.0, r.attribution[1].continuousObjective)
        assertEquals(-63.5, r.attribution[2].continuousObjective)
        assertEquals(63.5, r.attribution[3].continuousObjective)
        assertEquals("-27021597764222978/3", r.attribution[4].exactObjective)
        assertEquals(5, r.attribution.size)
    }

    @Test
    fun `calibration timing should find the best-valued incumbent when attribution arrives out of order`() {
        val r = satisfied(
            Attribution("first", exactObjective = "5", elapsedMs = 10, processElapsedMs = 110),
            Attribution("true-best", exactObjective = "-3", elapsedMs = 20, processElapsedMs = 120),
            Attribution("late-but-worse", exactObjective = "2", elapsedMs = 30, processElapsedMs = 130),
        )

        assertEquals(10L to 20L, SolveMetric.timings(r, maximize = false))
        assertEquals(110L to 120L, SolveMetric.processTimings(r, maximize = false))
    }

    @Test
    fun `calibration timing should compare on the continuous channel once any entry carries one`() {
        val r = satisfied(
            Attribution("integer", exactObjective = "9007199254740993", elapsedMs = 10),
            Attribution("continuous", exactObjective = "0", continuousObjective = 60.0, elapsedMs = 20),
            Attribution("mixed", exactObjective = "-3", continuousObjective = -63.5, elapsedMs = 30),
        )

        assertEquals(10L to 30L, SolveMetric.timings(r, maximize = false))
    }

    @Test
    fun `quarantine warning parsing should keep every stderr warning and nothing else`() {
        val stderr = "WARNING: Using incubator modules\n" +
            "% WARNING: portfolio arm ls/a quarantined: int 3 = 7 conflicts\n" +
            "% WARNING: portfolio arm bt/b quarantined: claimed infeasible against a verified incumbent\n"

        assertEquals(
            "ls/a quarantined: int 3 = 7 conflicts | bt/b quarantined: claimed infeasible against a verified incumbent",
            StderrDiagnostics().apply {
                stderr.forEach(::accept)
                finish()
            }.quarantines,
        )
        val unrelated = StderrDiagnostics().apply {
            "WARNING: Using incubator modules\n".forEach(::accept)
            finish()
        }
        assertNull(unrelated.quarantines)
    }
}
