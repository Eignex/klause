package com.eignex.klause.bench.lab

import com.eignex.lab.bench.BenchCase
import com.eignex.lab.bench.BenchContext
import org.junit.jupiter.api.io.TempDir
import org.junit.jupiter.params.ParameterizedTest
import org.junit.jupiter.params.provider.CsvSource
import org.junit.jupiter.params.provider.ValueSource
import java.nio.file.Files
import java.nio.file.Path
import kotlin.test.assertEquals
import kotlin.test.assertTrue

class LabRuntimeTest {
    @TempDir
    lateinit var worktree: Path

    @ParameterizedTest
    @ValueSource(strings = ["", "1", "4"])
    fun `tier override reaches only the installed solver JVM`(tier: String) {
        val parameters = if (tier.isEmpty()) emptyMap() else mapOf("jvm-tier" to tier)
        val settings = LabSettings(parameters)
        val case = BenchCase("case", settings.caseParameters("cp", 1), settings.resources())

        LabRuntime.environment(case, BenchContext(worktree, worktree = worktree))

        val preflight = Files.readAllLines(worktree.resolve("preflight.args"))
        val cli = Files.readAllLines(worktree.resolve("cli.args"))
        val expected = if (tier.isEmpty()) preflight else preflight + "\"-XX:TieredStopAtLevel=$tier\""
        assertEquals(expected, cli)
        assertTrue(preflight.none { "TieredStopAtLevel" in it })
    }

    @ParameterizedTest
    @CsvSource("none,false", "resources,false", "jfr,true", "compilation,true", "compilation+log,true")
    fun `CLI recording is requested only for profiling measurements`(measurement: String, recording: Boolean) {
        val settings = LabSettings(mapOf("measurement" to measurement))
        val case = BenchCase("case", settings.caseParameters("cp", 7), settings.resources())

        LabRuntime.environment(case, BenchContext(worktree, worktree = worktree))

        val args = Files.readString(worktree.resolve("cli.args"))
        assertEquals(recording, "StartFlightRecording=filename=$worktree/report/cli.jfr," in args)
    }

    @ParameterizedTest
    @ValueSource(booleans = [false, true])
    fun `harness recording is separate from CLI measurement`(recording: Boolean) {
        val settings = LabSettings(mapOf("harness-jfr" to recording.toString(), "measurement" to "none"))
        val case = BenchCase("case", settings.caseParameters("cp", 1), settings.resources())
        val input = Path.of("case", "input.json")
        val report = Path.of("case", "report")

        val command = LabRuntime.harnessCommand(case, input, report)

        assertEquals(recording, "-Dklause.bench.source-events=true" in command)
        assertEquals(recording, command.any { it.startsWith("-XX:StartFlightRecording=") })
        if (recording) assertTrue(command.any { "filename=$report/harness.jfr," in it })
        assertTrue("-Xmx512m" in command)
        assertEquals(listOf("solve-record", input.toString(), report.toString()), command.takeLast(3))
        assertEquals("none", case.parameters["measurement"])
    }
}
