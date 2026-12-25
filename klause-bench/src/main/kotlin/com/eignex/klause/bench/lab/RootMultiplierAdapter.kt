package com.eignex.klause.bench.lab

import com.eignex.klause.bench.catalog.Format
import com.eignex.klause.bench.metric.BuildProvenance
import com.eignex.klause.bench.metric.NativeCliBuild
import com.eignex.klause.bench.metric.SolveEvidence
import com.eignex.klause.bench.metric.SolveRecord
import com.eignex.klause.bench.metric.SolverInvocation
import com.eignex.klause.bench.metric.runtimeOptions
import com.eignex.klause.bench.report.Reports
import com.eignex.klause.bench.runner.Budget
import com.eignex.klause.bench.source.CorpusFetcher
import com.eignex.lab.bench.BenchCase
import com.eignex.lab.bench.BenchContext
import com.eignex.lab.bench.BenchDescriptor
import com.eignex.lab.bench.BenchRequest
import com.eignex.lab.bench.BenchResult
import com.eignex.lab.bench.BenchSuite
import java.io.File
import java.nio.file.Files
import java.time.Instant

/** Measures isolated, equally funded root multiplier producers and records the downstream solve. */
fun main(args: Array<String>) = runLabSuite(args, RootMultiplierAdapter)

internal object RootMultiplierAdapter : BenchSuite {
    private const val PREFIX = "param.multiplier-"

    private class WorkSetting(val default: Long, val minimum: Long)

    private val workSettings = linkedMapOf(
        "producer-work" to WorkSetting(32_000_000L, 1L),
        "check-work" to WorkSetting(64_000_000L, 1L),
        "warm-work" to WorkSetting(0L, 0L),
        "nodes" to WorkSetting(4_000L, 1L),
        "root-ms" to WorkSetting(15_000L, 1L),
    )
    private val settingKeys = (listOf("producer", "mps-policy") + workSettings.keys).map { "$PREFIX$it" }.toSet()

    // The request settings that change the planned cases, their runs or the sweep history that the lab keeps them in.
    // The suite runs its own profile instead of the CLI, so any other setting, such as an engine or a solver option,
    // would have no effect or be recorded without being applied.
    private val honoredSettings = LabSettings.SELECTORS + settingKeys + setOf(
        "cases", "selections", "solver-seeds", "repeats", "cpus", "memory-mib", "heap-mib", "timeout-ms",
        "compile-timeout-sec", "measurement", "gc", "comparison-series",
    )

    override fun describe() = BenchDescriptor("root-multipliers", "Paired LP root multiplier producers")

    override fun plan(request: BenchRequest): List<BenchCase> {
        val ignored = request.parameters.keys - honoredSettings
        require(ignored.isEmpty()) { "The root multiplier suite ignores $ignored; it reads $honoredSettings" }
        val own = request.parameters.filterKeys { it in settingKeys }
        for ((key, value) in own) {
            require(value.isNotBlank() && value.none(Char::isISOControl)) { "Invalid value for $key" }
        }
        val producer = own["${PREFIX}producer"]
        require(producer in setOf("census", "simplex"))
        val planner = if ("cases" in request.parameters) FrozenSourceSuite else KlauseLabSuite
        val ordinary = request.copy(parameters = request.parameters - own.keys)
        return planner.plan(ordinary).map { it.copy(parameters = own + it.parameters) }.onEach { case ->
            require(case.attributes["format"] in setOf("MPS", "OPB", "XCSP3") && case.resources.cpus == 1)
            require(case.inputs.size == 1 && case.inputs.single().role == "model")
            require(case.parameters["measurement"] == "resources")
            require(case.parameters.getValue("gc") == "default")
        }
    }

    override fun run(case: BenchCase, context: BenchContext): BenchResult {
        val report = context.reportPath()
        Files.createDirectories(report)
        val timestamp = Instant.now().toString()
        val revision = Reports.readGitSha()
        LabInputs.verify(case, context)
        val parameters = case.parameters
        val format = Format.valueOf(case.attributes.getValue("format"))
        val budget = Budget(parameters.getValue("timeout-ms").toLong())
        val input = LabInputs.path(case.inputs.single(), context).toFile()
        val root = CorpusFetcher.workspaceRoot()
        val profile = root.resolve("klause/build/lp-profile/jvm")
        val libraries = requireNotNull(profile.resolve("lib").listFiles()).filter { it.isFile && it.extension == "jar" }
            .sortedBy { it.name }
        val installed = root.resolve("klause-bench/build/install/klause-bench/lib")
        val solver = requireNotNull(installed.listFiles()).single {
            it.isFile && it.name.startsWith("klause-jvm-") && it.extension == "jar"
        }
        val classes = profile.resolve("classes")
        val javaHome = File(System.getProperty("java.home"))
        val javaOptions = listOf("-Xmx${parameters.getValue("heap-mib")}m", "-XX:ActiveProcessorCount=1")
        val environment = System.getenv() + ("KLAUSE_DEBUG" to "false")
        val identities = ComparisonProvenance.capture(classes, libraries)
        val provenance = BuildProvenance(
            SolveEvidence.fileHashes((listOf(solver) + libraries).associateBy { "lib/${it.name}" }),
            NativeCliBuild.treeIdentity(javaHome),
            runtimeOptions(environment) + ("javaOptions" to javaOptions.joinToString(" ")),
            System.getProperty("os.name"), System.getProperty("os.arch"), identities.retained,
        )
        val producer = parameters.getValue("${PREFIX}producer")
        val work = workSettings.mapValues { (name, setting) ->
            (parameters["$PREFIX$name"]?.toLong() ?: setting.default).also { require(it >= setting.minimum) }.toString()
        }
        val settings = mapOf("producer" to producer) + work + mapOf(
            "seed" to parameters.getValue("seed"),
            "format" to format.name,
            "mps-policy" to (parameters["${PREFIX}mps-policy"] ?: "exact"),
        )
        val baseCommand = listOf(javaHome.resolve("bin/java").absolutePath) + javaOptions + listOf(
            "-cp", (listOf(solver, classes) + libraries).joinToString(File.pathSeparator) { it.absolutePath },
            "com.eignex.klause.bench.profile.RootMultiplierProfile",
        )
        val invocation = invoke(input, budget, case, report.toFile(), environment, baseCommand, settings)
        val controls = KlauseLabSuite.comparisonControls(case) +
            mapOf("series" to "root-multipliers-v1", "debug" to "false") +
            identities.controls(provenance) + settings.filterKeys { it != "producer" }
        val reportedHash = invocation.stats["sourceSha256"]
        val resources = LabRuntime.resourceMetrics(report)
        val measured = resources.associate { it.name to it.value.toString() }
        val record = SolveRecord(
            case.attributes.getValue("problem"), "klause", "root-multipliers", case.resources.cpus,
            parameters.getValue("seed").toLong(), budget.timeoutMillis, "optimize",
            invocation.stats["maximize"] == "true", invocation.feasible, invocation.objective,
            timeToBestMs = null, proven = invocation.proven,
            stats = invocation.stats + ("producer" to producer) + measured,
            gitSha = revision, timestamp = timestamp, command = invocation.command, buildProvenance = provenance,
            buildFingerprint = provenance.fingerprint, elapsedMs = invocation.elapsedMs,
            sourceHashes = reportedHash?.let { mapOf("model" to it) }.orEmpty(),
            finalWitness = SolveEvidence.finalWitness(format, invocation.stdout),
            exactObjective = invocation.exactObjective,
            comparisonControls = controls, stderr = invocation.stderr, stderrComplete = invocation.stderrComplete,
            stderrCapture = invocation.stderrCapture,
        )
        val failure = KlauseLabSuite.failure(record) ?: when {
            reportedHash == null -> "Root profile did not report a source identity"
            invocation.stats["witnessRejected"] == "true" -> "Native source checking declined the point"
            invocation.stats["undercutsCheckedRoot"] == "true" -> "Source point is better than the checked bound"
            else -> null
        }
        return KlauseLabSuite.result(case, record, failure, resources, context.artifacts())
    }

    private fun invoke(
        input: File,
        budget: Budget,
        case: BenchCase,
        report: File,
        environment: Map<String, String>,
        command: List<String>,
        settings: Map<String, String>,
    ): SolverInvocation.Result = try {
        SolverInvocation.withSourceInput(input, budget) { plain, remaining ->
            val hash = SolveEvidence.fileHashes(mapOf("model" to plain)).getValue("model")
            case.attributes["sourcePlainSha256"]?.let { require(hash == it) { "Frozen decoded source changed" } }
            val arguments = settings.map { (name, value) -> "$name=$value" } +
                listOf("source=${plain.absolutePath}", "sha256=$hash", "timeout-ms=${remaining.timeoutMillis}")
            SolverInvocation.invoke(command + arguments, SolverInvocation.Dialect.PB_COMPETITION,
                hardTimeoutMs = remaining.hardTimeoutMs, captureDirectory = report,
                measureResources = true, startProcess = { invocation ->
                    ProcessBuilder(invocation).apply { environment().putAll(environment) }.start()
                })
        }
    } catch (failure: SolverInvocation.Failure) {
        failure.result.copy(stats = failure.result.stats + ("errorMessage" to failure.message.orEmpty()))
    }
}
