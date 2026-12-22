package com.eignex.klause.bench.lab

import com.eignex.klause.bench.catalog.Category
import com.eignex.klause.bench.catalog.Expected
import com.eignex.klause.bench.catalog.Format
import com.eignex.klause.bench.catalog.ProblemRef
import com.eignex.klause.bench.catalog.ProblemSource
import com.eignex.klause.bench.metric.SolverInvocation
import com.eignex.klause.bench.metric.SolverInvocationFakeProcess
import com.eignex.klause.bench.runner.Budget
import com.eignex.klause.bench.runner.ResolvedProblem
import com.eignex.lab.bench.BenchRequest
import org.junit.jupiter.params.ParameterizedTest
import org.junit.jupiter.params.provider.CsvSource
import java.io.File
import java.nio.file.Files
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertTrue

class NativeLpAdapterTest {
    @ParameterizedTest
    @CsvSource("mps-core,blend-tiny,MPS", "smtlib-qfnra-core-v1,exact/wide-exact-rational,SMTLIB")
    fun `native plans should preserve original inputs and label their runtime`(
        suite: String,
        name: String,
        format: String,
    ) {
        val request = BenchRequest(parameters = mapOf("suite" to suite, "name" to name))

        val case = NativeLpSuite.plan(request).single()

        assertEquals(format, case.attributes["format"])
        assertEquals("kotlin-native-linux-x86_64", case.attributes["cliRuntime"])
        assertEquals(1, case.resources.cpus)
        assertEquals("model", case.inputs.single().role)
    }

    @Test
    fun `native LP plans should reject other source formats`() {
        val request = BenchRequest(parameters = mapOf("suite" to "dimacs-core", "name" to "php4"))

        assertFailsWith<IllegalArgumentException> { NativeLpSuite.plan(request) }
    }

    @ParameterizedTest
    @CsvSource("cpus,2", "source-staging,temporary", "source-staging,cli", "harness-jfr,true")
    fun `native LP plans should reject unsupported controls`(key: String, value: String) {
        val request = BenchRequest(parameters = mapOf("suite" to "mps-core", "name" to "blend-tiny", key to value))

        assertFailsWith<IllegalArgumentException> { NativeLpSuite.plan(request) }
    }

    @Test
    fun `native SMT complete assignment requests the model on a staged copy`() {
        val root = Files.createTempDirectory("native-smt").toFile()
        try {
            val executable = root.resolve("klause.kexe").apply {
                writeText("fixture")
                setExecutable(true)
            }
            val source = root.resolve("input.smt2").apply { writeText("(check-sat)") }
            val ref = ProblemRef("source", Format.SMTLIB, ProblemSource.Prepared(source), Category.SAT,
                Expected.Unknown)
            val entry = ResolvedProblem(ref, lazy { error("unexpected model ingestion") })
            var input: List<String>? = null

            SolverInvocation.runCli(entry, SolverInvocation.Settings(completeAssignment = true),
                Budget(), false, executable) { command ->
                input = File(command.single { it.endsWith(".smt2") }).readLines()
                SolverInvocationFakeProcess("".byteInputStream(), stdout = "sat\n()\n")
            }

            assertEquals(listOf("(set-option :produce-models true)", "(check-sat)", "(get-model)"), input)
            assertEquals("(check-sat)", source.readText())
        } finally {
            root.deleteRecursively()
        }
    }

    @ParameterizedTest
    @CsvSource("MPS,source.mps,PB_COMPETITION", "SMTLIB,source.smt2,SMT_LIB")
    fun `native commands should use the selected executable and retain source controls`(
        format: Format,
        filename: String,
        dialect: String,
    ) {
        val root = Files.createTempDirectory("native-cli-command").toFile()
        try {
            val executable = root.resolve("klause-cli.kexe").apply {
                writeText("fixture")
                setExecutable(true)
            }
            val source = root.resolve(filename)
            val ref = ProblemRef("source", format, ProblemSource.Prepared(source), Category.OPTIMIZATION,
                Expected.Unknown)
            val entry = ResolvedProblem(ref, lazy { error("subprocess commands must not materialize a model") })

            val command = SolverInvocation.klauseCommand(entry,
                SolverInvocation.Settings(processors = 1, exact = true), Budget(1000), true, source, executable)

            assertEquals(executable.absolutePath, command.first())
            assertEquals(dialect, SolverInvocation.dialectFor(entry.ref.format).name)
            if (format == Format.MPS) assertTrue(command.windowed(2).contains(listOf("--format", "mps")))
            assertTrue(command.windowed(2).contains(listOf("-p", "1")))
            assertTrue("--exact" in command)
        } finally {
            root.deleteRecursively()
        }
    }
}
