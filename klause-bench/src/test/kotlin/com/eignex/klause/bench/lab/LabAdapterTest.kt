package com.eignex.klause.bench.lab

import com.eignex.klause.bench.catalog.Category
import com.eignex.klause.bench.catalog.Expected
import com.eignex.klause.bench.catalog.Format
import com.eignex.klause.bench.catalog.ProblemRef
import com.eignex.klause.bench.catalog.ProblemSource
import com.eignex.klause.bench.metric.SolveMetric
import com.eignex.klause.bench.metric.SolveRecord
import com.eignex.klause.bench.metric.SolverInvocation
import com.eignex.klause.bench.report.Reports
import com.eignex.klause.bench.runner.Budget
import com.eignex.lab.bench.*
import kotlinx.serialization.SerializationException
import org.junit.jupiter.params.ParameterizedTest
import org.junit.jupiter.params.provider.CsvSource
import org.junit.jupiter.params.provider.ValueSource
import java.nio.file.Files
import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertNull
import kotlin.test.assertTrue

class LabAdapterTest {
    @Test
    fun `planned shared includes remain valid after staging every selected source`() {
        val root = Files.createTempDirectory("lab-plan-includes-")
        val previous = System.getProperty("klause.workspace.root")
        try {
            System.setProperty("klause.workspace.root", root.toString())
            val directory = Files.createDirectory(root.resolve("models"))
            val request = BenchRequest(parameters = mapOf(
                "selections" to """[{"suite":"mzn-smoke","name":"argmax"},
                    {"suite":"mzn-smoke","name":"queens"}]""",
                "input-only" to "true",
            ))

            val cases = KlauseLabSuite.plan(request) { ref, inputOnly ->
                val model = Files.writeString(directory.resolve("${ref.name}.mzn"), "solve satisfy;\n")
                LabInputs.resolve(ref.copy(source = ProblemSource.Prepared(model.toFile()), data = null), inputOnly)
            }

            assertEquals(2, cases.size)
            val context = BenchContext(root, worktree = root)
            cases.forEach { LabInputs.verify(it, context) }
        } finally {
            if (previous == null) {
                System.clearProperty("klause.workspace.root")
            } else {
                System.setProperty("klause.workspace.root", previous)
            }
            root.toFile().deleteRecursively()
        }
    }

    @ParameterizedTest
    @ValueSource(booleans = [false, true])
    fun `unmatched selections should reject the complete plan`(includeMatchedSource: Boolean) {
        val missing = """{"suite":"dimacs-core","name":"missing-lab-source"}"""
        val selections = if (includeMatchedSource) {
            """[{"suite":"dimacs-core","name":"php4"},$missing]"""
        } else {
            "[$missing]"
        }

        val failure = assertFailsWith<IllegalArgumentException> {
            KlauseLabSuite.plan(BenchRequest(parameters = mapOf("selections" to selections)))
        }

        assertContains(failure.message.orEmpty(), "missing-lab-source")
    }

    @Test
    fun `matched selections should retain every source seed and repeat block`() {
        val cases = KlauseLabSuite.plan(
            BenchRequest(parameters = mapOf(
                "selections" to """[{"suite":"dimacs-core","name":"php4"},
                    {"suite":"mps-core","name":"blend-tiny"}]""",
                "solver-seeds" to "1,3",
                "repeats" to "2",
            )),
        )

        assertEquals(listOf("php4", "blend-tiny"), cases.map { it.attributes.getValue("problem") }.distinct())
        assertEquals(8, cases.map { it.id }.distinct().size)
    }

    @Test
    fun `paired propagation controls retain source identity and distinct case identities`() {
        val cases = KlauseLabSuite.plan(
            BenchRequest(
                parameters = mapOf(
                    "suite" to "dimacs-core",
                    "name" to "php4",
                    "engines" to "cp",
                    "propagation-controls" to "true",
                )
            )
        )

        assertEquals(3, cases.map { it.id }.distinct().size)
        assertEquals(1, cases.map { it.inputs }.distinct().size)
        assertEquals(1, cases.map { it.attributes.getValue("pairKey") }.distinct().size)
        assertEquals(listOf("false", "true", "true"), cases.map { it.parameters["param.propagation-attribution"] })
        assertEquals(listOf("false", "false", "true"), cases.map { it.parameters["param.historical-table-reasons"] })
    }

    @Test
    fun `paired propagation controls reject conflicting switch overrides`() {
        assertFailsWith<IllegalArgumentException> {
            LabSettings(
                mapOf(
                    "engines" to "cp",
                    "propagation-controls" to "true",
                    "param.historical-table-reasons" to "false",
                )
            )
        }
    }

    @ParameterizedTest
    @ValueSource(strings = ["param.source-validation", "param.source-validation-gzip"])
    fun `source checks are requested from the lab instead of the solver`(key: String) {
        val failure = assertFailsWith<IllegalArgumentException> { LabSettings(mapOf(key to "true")) }

        assertContains(failure.message.orEmpty(), "bench.sourceValidation")
    }

    @ParameterizedTest
    @CsvSource("harness-jfr,true", "source-staging,cli", "jvm-tier,4")
    fun `input only plans reject execution controls`(key: String, value: String) {
        assertFailsWith<IllegalArgumentException> {
            LabSettings(mapOf("input-only" to "true", key to value))
        }
    }

    @ParameterizedTest
    @CsvSource(
        "typo,true", "cpus,0", "memory-mib,1023", "repeats,0", "timeout-ms,0", "engines,no-such-engine",
        "debug,yes", "exact,yes", "measurement,arbitrary", "heap-mib,511", "gc,arbitrary", "compile-timeout-sec,0",
        "max,no", "lp,invalid", "presolve,invalid", "param.,value", "complete-assignment,yes", "compiler-seed,3",
        "source-staging,arbitrary", "harness-jfr,yes", "verbose,yes", "jvm-tier,invalid",
    )
    fun `invalid controls fail validation`(key: String, value: String) {
        assertFailsWith<IllegalArgumentException> { LabSettings(mapOf(key to value)) }
    }

    @Test
    fun `case memory reservation sizes from heap plus headroom without changing default heap`() {
        val defaultSettings = LabSettings(emptyMap())
        assertEquals(2560L, defaultSettings.heap)
        assertEquals(3072L, defaultSettings.memory)

        val largeHeap = LabSettings(mapOf("heap-mib" to "4096"))
        assertEquals(4096L, largeHeap.heap)
        assertEquals(4608L, largeHeap.memory)

        val roomyMemory = LabSettings(mapOf("memory-mib" to "4096"))
        assertEquals(2560L, roomyMemory.heap)
        assertEquals(4096L, roomyMemory.memory)

        val smallMemory = LabSettings(mapOf("memory-mib" to "2048"))
        assertEquals(1536L, smallMemory.heap)
        assertEquals(2048L, smallMemory.memory)

        assertFailsWith<IllegalArgumentException> {
            LabSettings(mapOf("memory-mib" to "3072", "heap-mib" to "2561"))
        }
    }

    @Test
    fun `compiler seed remains explicit in each planned seed and repeat block`() {
        val cases = KlauseLabSuite.plan(
            BenchRequest(
                parameters = mapOf(
                    "suite" to "dimacs-core",
                    "name" to "php4",
                    "compiler-seed" to "1",
                    "solver-seeds" to "1,3",
                    "repeats" to "2",
                )
            )
        )

        assertEquals(4, cases.size)
        assertEquals(setOf("1"), cases.map { it.parameters["compiler-seed"] }.toSet())
        assertEquals(setOf("1", "3"), cases.map { it.parameters["seed"] }.toSet())
        assertEquals(4, cases.map { it.attributes["comparisonKey"] }.toSet().size)
    }

    @Test
    fun `comparison controls distinguish resource and deadline policies`() {
        fun controls(parameters: Map<String, String>): Map<String, String> {
            val settings = LabSettings(parameters)
            return KlauseLabSuite.comparisonControls(
                BenchCase("case", settings.caseParameters("cp", 3), settings.resources()),
            )
        }
        val baseline = controls(emptyMap())

        assertEquals("matched-source-v1", baseline["policy"])
        assertEquals("3", baseline["solverSeed"])
        assertEquals("1", baseline["compilerSeed"])
        assertEquals("cli-inclusive-v1", baseline["deadlinePolicy"])
        assertEquals("cache", baseline["sourceStaging"])
        assertEquals("false", baseline["harnessJfr"])
        assertEquals("auto", baseline["verbose"])
        assertEquals("2", controls(mapOf("cpus" to "2"))["cpus"])
        assertEquals("5000", controls(mapOf("timeout-ms" to "5000"))["solverBudgetMs"])
        assertEquals("true", controls(mapOf("exact" to "true"))["exact"])
    }

    @ParameterizedTest
    @ValueSource(booleans = [false, true])
    fun `verbosity should remain explicit in planned parameters and comparison controls`(verbose: Boolean) {
        val settings = LabSettings(mapOf("verbose" to verbose.toString(), "param.portfolio-progress" to "true"))
        val case = BenchCase("case", settings.caseParameters("cp", 3), settings.resources())

        val controls = KlauseLabSuite.comparisonControls(case)

        assertEquals(verbose.toString(), case.parameters["verbose"])
        assertEquals("true", case.parameters["param.portfolio-progress"])
        assertEquals(verbose.toString(), controls["verbose"])
    }

    @ParameterizedTest
    @ValueSource(strings = ["cache", "temporary", "cli"])
    fun `source staging choice remains explicit in comparison controls`(target: String) {
        val settings = LabSettings(mapOf("source-staging" to target))
        val case = BenchCase("case", settings.caseParameters("cp", 3), settings.resources())

        val controls = KlauseLabSuite.comparisonControls(case)

        assertEquals(target, controls["sourceStaging"])
    }

    @ParameterizedTest
    @ValueSource(booleans = [false, true])
    fun `harness recording choice remains explicit in comparison controls`(recording: Boolean) {
        val settings = LabSettings(mapOf("harness-jfr" to recording.toString()))
        val case = BenchCase("case", settings.caseParameters("cp", 3), settings.resources())

        val controls = KlauseLabSuite.comparisonControls(case)

        assertEquals(recording.toString(), controls["harnessJfr"])
    }

    @ParameterizedTest
    @ValueSource(strings = ["default,+sparsify", "off,+affine", "aggressive,-structural"])
    fun `presolve pass controls should reach the subprocess unchanged`(spec: String) {
        val settings = LabSettings(mapOf("presolve" to spec))

        assertEquals(spec, settings.caseParameters("cp", 3)["presolve"])
    }

    @ParameterizedTest
    @ValueSource(strings = ["default,+missing", "default,affine", "off,-missing"])
    fun `unknown presolve pass controls should fail before planning`(spec: String) {
        assertFailsWith<IllegalArgumentException> { LabSettings(mapOf("presolve" to spec)) }
    }

    @Test
    fun `case resource ceilings include compilation and subprocess shutdown`() {
        val settings = LabSettings(mapOf("timeout-ms" to "1000", "compile-timeout-sec" to "30", "cpus" to "2"))
        val resources = settings.resources()
        assertEquals(202L, resources.timeoutSeconds)
        assertEquals(2, resources.cpus)
        assertEquals(LabSettings.runtimeTags(), resources.requiredTags)
        assertEquals(emptySet(), settings.resources(compilerStaged = false).requiredTags)
    }

    @ParameterizedTest
    @CsvSource(
        "Mac OS X,aarch64,mac,arm64",
        "Mac OS X,arm64,mac,arm64",
        "Mac OS X,x86_64,mac,x86_64",
        "Linux,amd64,linux,x86_64",
    )
    fun `prepared solver cases retain their build platform`(
        os: String,
        arch: String,
        platform: String,
        architecture: String,
    ) {
        assertEquals(setOf("platform:$platform", "arch:$architecture"), LabSettings.runtimeTags(os, arch))
    }

    @Test
    fun `input checks reject changed bytes after relocation`() {
        val root = Files.createTempDirectory("lab-input-")
        try {
            Files.writeString(root.resolve("model with spaces.cnf"), "changed")
            val case = BenchCase("case", inputs = listOf(BenchInput("model with spaces.cnf", sha256 = "0".repeat(64))))
            assertFailsWith<IllegalArgumentException> {
                LabInputs.verify(
                    case,
                    BenchContext(root.resolve("out"), worktree = root),
                )
            }
        } finally {
            root.toFile().deleteRecursively()
        }
    }

    @Test
    fun `runtime artifacts retain exact options for paths containing spaces`() {
        val root = Files.createTempDirectory("lab runtime ")
        try {
            val settings = LabSettings(mapOf("measurement" to "compilation+log", "debug" to "false", "gc" to "serial"))
            val case = BenchCase("case", settings.caseParameters("cp", 7), settings.resources())
            val environment = LabRuntime.environment(
                case,
                BenchContext(root.resolve("out with spaces"), worktree = root),
            )
            val args = Files.readString(root.resolve("out with spaces/cli.args"))
            val preflight = Files.readString(root.resolve("out with spaces/preflight.args"))
            assertTrue(args.contains("-XX:StartFlightRecording=filename="))
            assertTrue(args.contains("jdk.ClassLoad#enabled=true,jdk.ClassLoad#threshold=0ms"))
            assertTrue(args.contains("-XX:+LogCompilation"))
            assertFalse(preflight.contains("StartFlightRecording"))
            assertEquals("false", environment["KLAUSE_DEBUG"])
        } finally {
            root.toFile().deleteRecursively()
        }
    }

    @ParameterizedTest
    @CsvSource("none,false", "resources,false", "jfr,true", "compilation,true", "compilation+log,true")
    fun `only recorded CLI processes should request an in process profile summary`(
        measurement: String,
        recordsJfr: Boolean,
    ) {
        val root = Files.createTempDirectory("lab profile ")
        try {
            val output = root.resolve("out with spaces")
            val settings = LabSettings(mapOf("measurement" to measurement))
            val case = BenchCase("case", settings.caseParameters("cp", 7), settings.resources())

            val environment = LabRuntime.environment(case, BenchContext(output, worktree = root))

            assertEquals(if (recordsJfr) output.resolve("report").toString() else null,
                environment["KLAUSE_LAB_PROFILE_DIR"])
        } finally {
            root.toFile().deleteRecursively()
        }
    }

    @ParameterizedTest
    @CsvSource("unsupported,false", "killed,false", "loadError,true", "errorMessage,true")
    fun `domain refusals and timeouts remain distinct from failures`(stat: String, failed: Boolean) {
        val ref = ProblemRef("case", Format.DIMACS, ProblemSource.Vendored("absent"), Category.CSP, Expected.Unknown)
        val record = SolveMetric.loadFailureRecord(
            ref,
            SolverInvocation.Settings(),
            Budget(1000),
            "timestamp",
            null,
            IllegalArgumentException("unavailable"),
        ).copy(
            command = "solve",
            stats = mapOf(
                stat to
                    if (stat == "killed") "hard-timeout" else "reason",
            ),
        )
        assertEquals(failed, KlauseLabSuite.failure(record) != null)
    }

    @Test
    fun `failure after a verdict keeps the domain result and fails the case`() {
        val ref = ProblemRef("case", Format.DIMACS, ProblemSource.Vendored("absent"), Category.CSP, Expected.Unknown)
        val record = SolveMetric.loadFailureRecord(
            ref,
            SolverInvocation.Settings(),
            Budget(1000),
            "timestamp",
            null,
            IllegalArgumentException("unavailable"),
        ).copy(command = "solve", feasible = true, stats = mapOf("exit" to "7"))
        assertTrue(KlauseLabSuite.failure(record) != null)
        assertEquals(true, record.feasible)
        assertNull(record.objective)
    }

    @Test
    fun `the handed over solve record is read and not retained beside the result`() {
        val report = Files.createTempDirectory("lab-handoff-")
        try {
            val ref =
                ProblemRef("case", Format.DIMACS, ProblemSource.Vendored("absent"), Category.CSP, Expected.Unknown)
            val record = SolveMetric.loadFailureRecord(
                ref,
                SolverInvocation.Settings(),
                Budget(1000),
                "timestamp",
                null,
                IllegalArgumentException("unavailable"),
            )
            val handoff = report.resolve(KlauseLabSuite.RECORD_HANDOFF)
            Files.writeString(handoff, Reports.json.encodeToString(SolveRecord.serializer(), record))

            val taken = KlauseLabSuite.takeRecord(report)

            assertEquals(record, taken)
            assertFalse(Files.exists(handoff))
        } finally {
            report.toFile().deleteRecursively()
        }
    }

    @Test
    fun `an unreadable handed over record stays for diagnosis`() {
        val report = Files.createTempDirectory("lab-handoff-")
        try {
            val handoff = Files.writeString(report.resolve(KlauseLabSuite.RECORD_HANDOFF), "{")

            assertFailsWith<SerializationException> { KlauseLabSuite.takeRecord(report) }

            assertTrue(Files.exists(handoff))
        } finally {
            report.toFile().deleteRecursively()
        }
    }

    @Test
    fun `include discovery ignores comments and output strings`() {
        val source = """
            % include "ignored.mzn";
            /* include "also ignored.mzn"; */
            output ["include \"text.mzn\";"];
            include /* comment */ "../space and % sign/companion.mzn";
        """.trimIndent()
        assertEquals(listOf("../space and % sign/companion.mzn"), LabInputs.includeNames(source))
    }
}
