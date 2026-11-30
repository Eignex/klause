package com.eignex.klause.bench.lab

import com.eignex.klause.bench.catalog.Format
import com.eignex.klause.bench.metric.BuildProvenance
import com.eignex.klause.bench.metric.NativeCliBuild
import com.eignex.klause.bench.metric.SolveEvidence
import com.eignex.klause.bench.metric.SolveRecord
import com.eignex.klause.bench.metric.SolverInvocation
import com.eignex.klause.bench.metric.runtimeOptions
import com.eignex.klause.bench.metric.sha256
import com.eignex.klause.bench.report.Reports
import com.eignex.klause.bench.runner.Budget
import com.eignex.klause.bench.source.CorpusFetcher
import com.eignex.lab.bench.BenchCase
import com.eignex.lab.bench.BenchCli
import com.eignex.lab.bench.BenchContext
import com.eignex.lab.bench.BenchDescriptor
import com.eignex.lab.bench.BenchRequest
import com.eignex.lab.bench.BenchResult
import com.eignex.lab.bench.BenchStatus
import com.eignex.lab.bench.BenchSuite
import kotlinx.serialization.json.JsonObject
import java.io.File
import java.nio.file.Files
import java.time.Instant

/** Measures isolated, equally funded root multiplier producers and records the downstream solve. */
fun main(args: Array<String>) {
    val protocol = System.out
    System.setOut(System.err)
    configureLabPaths()
    BenchCli.execute(RootMultiplierAdapter, args, stdout = protocol)
}

internal object RootMultiplierAdapter : BenchSuite {
    override fun describe() = BenchDescriptor("root-multipliers", "Paired LP root multiplier producers")

    override fun plan(request: BenchRequest): List<BenchCase> {
        val producer = request.parameters["param.multiplier-producer"]
        require(producer in setOf("census", "simplex", "pdhg", "proof-replay"))
        val planner = if ("cases" in request.parameters) FrozenSourceSuite else KlauseLabSuite
        return planner.plan(request).onEach { case ->
            require(case.attributes["format"] in setOf("MPS", "OPB", "XCSP3") && case.resources.cpus == 1)
            require(case.inputs.size == 1 && case.inputs.single().role == "model")
            require(case.parameters["measurement"] == "resources")
            require(case.parameters.getValue("gc") == "default")
            if (producer == "proof-replay") {
                require(case.attributes["format"] == "MPS" && case.parameters["exact"] == "true")
                require(case.parameters["param.proof-replay-learning"] in
                    setOf("Automatic", "Disabled", "Withheld", "WholeCutoff", "WholeCutoffWithheld",
                        "WholeCutoffRetainPriority", "WholeCutoffRetainRank", "WholeCutoffRetainFifo",
                        "WholeCutoffFifoSkipRefuted", "WholeCutoffFifoNamed", "WholeCutoffFifoTrail",
                        "WholeCutoffNamedWithheld", "WholeCutoffFifoTrailWithheld",
                        "WholeCutoffFifoTrailCutoffWithheld", "SecondCutoffReceiver", "SecondCutoffReceiverWithheld"))
                require(!case.parameters["param.proof-replay-incumbents"].isNullOrBlank())
            }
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
        val javaOptions = listOf("-Xmx${parameters.getValue("heap-mib")}m", "-XX:ActiveProcessorCount=1",
            "--enable-native-access=ALL-UNNAMED", "--add-modules=jdk.incubator.vector")
        val environment = System.getenv() + ("KLAUSE_DEBUG" to "false")
        val identities = ComparisonProvenance.capture(classes, libraries)
        val provenance = BuildProvenance(
            SolveEvidence.fileHashes((listOf(solver) + libraries).associateBy { "lib/${it.name}" }),
            NativeCliBuild.treeIdentity(javaHome),
            runtimeOptions(environment) + ("javaOptions" to javaOptions.joinToString(" ")),
            System.getProperty("os.name"), System.getProperty("os.arch"), identities.retained,
        )
        val producer = parameters.getValue("param.multiplier-producer")
        val settings = mapOf(
            "producer" to producer,
            "producer-work" to integerParameter(case, "producer-work", 32_000_000L, 1L),
            "check-work" to integerParameter(case, "check-work", 64_000_000L, 1L),
            "warm-work" to integerParameter(case, "warm-work", 0L, 0L),
            "nodes" to integerParameter(case, "nodes", 4_000L, 1L),
            "root-ms" to integerParameter(case, "root-ms", 15_000L, 1L),
            "seed" to parameters.getValue("seed"),
            "format" to format.name,
            "mps-policy" to (parameters["param.multiplier-mps-policy"] ?: "exact"),
        ) + if (producer == "proof-replay") mapOf(
            "proof-mode" to parameters.getValue("param.proof-replay-learning"),
            "proof-incumbents" to parameters.getValue("param.proof-replay-incumbents"),
            "proof-work" to (parameters["param.proof-replay-work"] ?: "200000"),
            "proof-slice-work" to (parameters["param.proof-replay-slice-work"]?.toLong() ?: 64L)
                .also { require(it > 0L) }.toString(),
        ) + listOfNotNull(
            parameters["param.proof-replay-segments"]?.let {
                "proof-segments" to it.toLong().also { count -> require(count > 0L) }.toString()
            },
            parameters["param.proof-replay-slice-offers"]?.let { "proof-slice-offers" to it },
            parameters["param.proof-replay-slice-stops"]?.let { "proof-slice-stops" to it },
        ) else emptyMap()
        val baseCommand = listOf(javaHome.resolve("bin/java").absolutePath) + javaOptions + listOf(
            "-cp", (listOf(solver, classes) + libraries).joinToString(File.pathSeparator) { it.absolutePath },
            "com.eignex.klause.bench.profile.RootMultiplierProfile",
        )
        val invocation = invoke(input, budget, case, report.toFile(), environment, baseCommand, settings)
        val controls = KlauseLabSuite.comparisonControls(case) + mapOf(
            "series" to if (producer == "proof-replay") "numerical-proof-replay-v1" else "root-multipliers-v1",
            "runtimeFingerprint" to ComparisonProvenance.runtimeFingerprint(provenance),
            "harnessFingerprint" to identities.harnessFingerprint,
            "libraryFingerprint" to identities.libraryFingerprint,
        ) + settings.filterKeys { it != "producer" && it != "proof-mode" && it != "proof-incumbents" } +
            settings["proof-incumbents"]?.let { mapOf("proofIncumbentsSha256" to sha256(it.toByteArray())) }.orEmpty()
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
        Files.writeString(report.resolve("solve-record.json"),
            Reports.json.encodeToString(SolveRecord.serializer(), record))
        return BenchResult(case.id, if (failure == null) BenchStatus.SUCCESS else BenchStatus.FAILED,
            metrics = KlauseLabSuite.metrics(record) + resources, artifacts = context.artifacts(),
            details = Reports.json.encodeToJsonElement(SolveRecord.serializer(), record) as JsonObject,
            message = failure)
    }

    private fun integerParameter(case: BenchCase, name: String, default: Long, minimum: Long): String =
        (case.parameters["param.multiplier-$name"]?.toLong() ?: default).also { require(it >= minimum) }.toString()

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
                hardTimeoutMs = remaining.timeoutMillis * 2L + 20_000L, captureDirectory = report,
                measureResources = true, startProcess = { invocation ->
                    ProcessBuilder(invocation).apply { environment().putAll(environment) }.start()
                })
        }
    } catch (failure: SolverInvocation.Failure) {
        failure.result.copy(stats = failure.result.stats + ("errorMessage" to failure.message.orEmpty()))
    }
}
