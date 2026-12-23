package com.eignex.klause.bench.lab

import com.eignex.klause.bench.catalog.Category
import com.eignex.klause.bench.catalog.Expected
import com.eignex.klause.bench.catalog.Format
import com.eignex.klause.bench.catalog.ProblemRef
import com.eignex.klause.bench.catalog.ProblemSource
import com.eignex.klause.bench.metric.HarnessTimings
import com.eignex.klause.bench.metric.InstalledBuild
import com.eignex.klause.bench.metric.InstanceClassifier
import com.eignex.klause.bench.metric.InstanceFeatures
import com.eignex.klause.bench.metric.SolveMetric
import com.eignex.klause.bench.metric.SolveRecord
import com.eignex.klause.bench.metric.SolverInvocation
import com.eignex.klause.bench.metric.sha256
import com.eignex.klause.bench.profile.HarnessRecording
import com.eignex.klause.bench.profile.SourcePreparationCapture
import com.eignex.klause.bench.report.Reports
import com.eignex.klause.bench.runner.Budget
import com.eignex.klause.bench.source.CommittedCorpusFeatures
import com.eignex.klause.bench.source.CorpusFetcher
import com.eignex.klause.bench.source.CorpusFiles
import com.eignex.klause.bench.source.SourceStaging
import com.eignex.klause.bench.target.collectionOf
import com.eignex.lab.bench.*
import kotlinx.serialization.json.JsonObject
import java.io.File
import java.io.PrintStream
import java.nio.file.Files
import java.nio.file.Path
import java.time.Instant
import com.eignex.klause.bench.target.BenchCli as KlauseCli

/** Repository-owned lab planning and installed-CLI execution entry point. */
fun main(args: Array<String>) {
    val protocolOutput = prepareLabOutput()
    if (args.firstOrNull() == "solve-record") {
        require(args.size == 3)
        val case = BenchProtocol.json.decodeFromString<BenchCase>(Files.readString(Path.of(args[1])))
        val output = Path.of(args[2])
        val record = KlauseLabSuite.solveRecord(
            case,
            BenchContext(
                output.parent,
                worktree = Path.of(requireNotNull(System.getenv("LAB_WORKTREE"))),
                corpusDirectory = System.getenv("LAB_CORPUS")?.let(Path::of),
            ),
        )
        Files.writeString(
            output.resolve(KlauseLabSuite.RECORD_HANDOFF),
            Reports.json.encodeToString(SolveRecord.serializer(), record),
        )
    } else {
        BenchCli.execute(KlauseLabSuite, args, stdout = protocolOutput)
    }
}

internal fun runLabSuite(args: Array<String>, suite: BenchSuite) {
    BenchCli.execute(suite, args, stdout = prepareLabOutput())
}

private fun prepareLabOutput(): PrintStream {
    val protocolOutput = System.out
    System.setOut(System.err)
    configureLabPaths()
    return protocolOutput
}

internal fun BenchCase.cliSettings(
    context: BenchContext,
    observeSourceHarness: Boolean = false,
): SolverInvocation.Settings {
    val p = parameters
    return SolverInvocation.Settings(
        engine = p.getValue("engine").takeUnless { it == "default" },
        processors = resources.cpus,
        seed = p.getValue("seed").toLong(),
        params = p.filterKeys { it.startsWith("param.") }.map { (k, v) -> "${k.removePrefix("param.")}=$v" },
        lp = p["lp"],
        presolve = p["presolve"],
        exact = p["exact"]?.toBooleanStrict() ?: false,
        captureDirectory = context.outputDirectory.resolve("report").toFile(),
        completeAssignment = p["complete-assignment"]?.toBooleanStrict() ?: false,
        measureResources = p.getValue("measurement") != "none",
        sourceStaging = SourceStaging.parse(p["source-staging"] ?: "cache"),
        observeSourceHarness = observeSourceHarness,
        verbose = p["verbose"]?.toBooleanStrict(),
    )
}

internal fun configureLabPaths() {
    System.getenv("LAB_WORKTREE")?.let { tree ->
        System.setProperty("klause.workspace.root", tree)
        System.setProperty("klause.bench.minizinc", Path.of(tree, LabInputs.RUNTIME, "bin/minizinc").toString())
    }
    System.getenv("LAB_CORPUS")?.let { System.setProperty("klause.bench.corpusCache", it) }
    System.getenv("LAB_DECLARED_INPUTS")?.let { System.setProperty("klause.bench.declaredInputs", it) }
    System.setProperty("klause.bench.cache", "false")
}

internal object KlauseLabSuite : BenchSuite {
    // The report file through which the solve subprocess hands its record to run.
    internal const val RECORD_HANDOFF = "solve-record.json"

    override fun describe() = BenchDescriptor(
        "klause-bench",
        "Frozen catalog workloads and installed CLI solve records",
    )

    override fun plan(request: BenchRequest): List<BenchCase> = plan(request, LabInputs::resolve)

    internal fun plan(
        request: BenchRequest,
        resolveInputs: (ProblemRef, Boolean) -> List<BenchInput>,
    ): List<BenchCase> {
        val settings = LabSettings(request.parameters)
        val selectedProblems = settings.selections.flatMap { selection ->
            KlauseCli.selectProblems(selection).also { selected ->
                require(selected.isNotEmpty()) { "No problems match selection: $selection" }
            }
        }
            .distinctBy { it.suite to it.ref.name }
        val resolved = selectedProblems.map { selected ->
            val ref = selected.ref
            require(ref.source !is ProblemSource.InCode) { "Lab subprocess solves require file-backed inputs" }
            selected to resolveInputs(ref, settings.inputOnly)
        }
        val compilerTrees = mutableMapOf<Path, String>()
        return resolved.flatMap { (selected, inputs) ->
            val ref = selected.ref
            val trees = LabInputs.treeHashes(inputs, compilerTrees)
            val collection = collectionOf(ref)
            val features = declaredFeatures(ref, collection, inputs)
            settings.engines.flatMap { engine ->
                val variant = if (settings.engines.size > 1) "$engine/" else ""
                settings.seeds.flatMap { seed ->
                    (0 until settings.repeats).map { repeat ->
                        BenchCase(
                            "${selected.suite}/${ref.name}/$engine/$seed/$repeat",
                            settings.caseParameters(engine, seed),
                            settings.resources(compilerStaged = inputs.any { it.role == "compiler" }),
                            inputs = inputs,
                            attributes = trees + features + mapOf(
                                "suite" to selected.suite,
                                "comparisonKey" to "${selected.suite}/${ref.name}/$variant$seed/$repeat",
                                "pairKey" to "${selected.suite}/${ref.name}/$variant$seed/$repeat",
                                "seed" to seed.toString(),
                                "budgetMs" to settings.timeout.toString(),
                                "problem" to ref.name,
                                "collection" to collection,
                                "family" to (ref.family ?: ref.name.substringBefore('/')),
                                "format" to ref.format.name,
                                "category" to ref.category.name,
                                "license" to ref.license,
                                "expected" to ref.expected.toString(),
                                "tags" to ref.tags.sorted().joinToString(","),
                                "recordSchema" to "solver-v1",
                                "repeat" to repeat.toString(),
                                "validationPolicy" to "reported-result-v1",
                            ),
                        )
                    }
                }
            }
        }.also { require(it.isNotEmpty()) { "Selection matched no problems" } }
    }

    internal fun declaredFeatures(ref: ProblemRef, collection: String, inputs: List<BenchInput>): Map<String, String> {
        InstanceClassifier.classifyDeclared(ref.format, collection)?.let { return featureAttributes(it) }
        CommittedCorpusFeatures.lookup(ref, collection, inputs)?.let { entry ->
            return buildMap {
                if (entry.structure.isNotEmpty()) put("structure", entry.structure)
                if (entry.logic.isNotEmpty()) put("logic", entry.logic)
                if (entry.themes.isNotEmpty()) put("themes", entry.themes.sorted().joinToString(","))
            }
        }
        classifyLocal(ref, inputs)?.let { return featureAttributes(it) }
        return emptyMap()
    }

    private fun featureAttributes(features: InstanceFeatures): Map<String, String> = buildMap {
        if (features.structure.isNotEmpty()) put("structure", features.structure)
        if (features.logic.isNotEmpty()) put("logic", features.logic)
        if (features.themes.isNotEmpty()) put("themes", features.themes.sorted().joinToString(","))
    }

    // Classifies local repo fixtures and already-materialized inputs without touching the network.
    private fun classifyLocal(ref: ProblemRef, inputs: List<BenchInput>): InstanceFeatures? {
        fun unwrap(source: ProblemSource): ProblemSource =
            if (source is ProblemSource.MpsFeasibility) unwrap(source.source) else source
        return runCatching {
            when (val source = unwrap(ref.source)) {
                is ProblemSource.Prepared ->
                    InstanceClassifier.classifyFile(ref.format, source.file, source.includes)

                is ProblemSource.Vendored -> {
                    val file = CorpusFetcher.workspaceRoot().resolve(source.workspaceRelPath)
                    if (file.isFile) InstanceClassifier.classifyFile(ref.format, file) else null
                }

                else -> {
                    val model = inputs.firstOrNull { it.role == "model" } ?: return null
                    val file = localInputFile(model) ?: return null
                    if (!file.isFile || file.length() == 0L) return null
                    val includeDirs = if (ref.format == Format.MINIZINC) {
                        inputs.filter { it.role == "include" }.mapNotNull(::localInputFile).filter { it.isDirectory }
                    } else {
                        emptyList()
                    }
                    InstanceClassifier.classifyFile(ref.format, file, includeDirs)
                }
            }
        }.getOrNull()
    }

    private fun localInputFile(input: BenchInput): File? {
        val candidate = when (input.root) {
            BenchInputRoot.SOURCE -> runCatching { CorpusFetcher.workspaceRoot().resolve(input.path) }.getOrNull()
            BenchInputRoot.CORPUS -> CorpusFetcher.cacheRoot.resolve(input.path)
        } ?: return null
        return if (candidate.exists()) candidate else File(candidate.path + CorpusFiles.SUFFIX).takeIf { it.isFile }
    }

    internal fun solveRecord(case: BenchCase, context: BenchContext): SolveRecord {
        val timings = HarnessTimings()
        val started = timings.start()
        timings.measure("harnessInputVerificationMs") {
            SourcePreparationCapture.measure("input-verification") { LabInputs.verify(case, context) }
        }
        val inputStarted = timings.start()
        fun source(input: BenchInput) = ProblemSource.Prepared(LabInputs.path(input, context).toFile())
        val includes = case.inputs.filter { it.role == "include" }.map { source(it).file }
        val ref = ProblemRef(
            case.attributes.getValue("problem"),
            Format.valueOf(case.attributes.getValue("format")),
            source(case.inputs.single { it.role == "model" }).copy(includes = includes),
            Category.valueOf(case.attributes.getValue("category")),
            Expected.Unknown,
            data = case.inputs.singleOrNull { it.role == "data" }?.let(::source),
        )
        val p = case.parameters
        System.setProperty("klause.bench.mzn.timeoutSec", p.getValue("compile-timeout-sec"))
        val settings = case.cliSettings(context, observeSourceHarness = p.getValue("debug").toBooleanStrict())
        val budget = Budget(p.getValue("timeout-ms").toLong())
        timings.finish("harnessInputSetupMs", inputStarted)
        val record = if (ref.format == Format.JSON_SCHEMA) {
            val reason = "JSON schema is an in-process catalog format; the installed CLI has no schema frontend"
            SolveMetric.loadFailureRecord(
                ref,
                settings,
                budget,
                Instant.now().toString(),
                Reports.readGitSha(),
                IllegalArgumentException(reason),
            ).copy(
                command = "UNSUPPORTED",
                stats = mapOf("unsupported" to reason),
                buildProvenance = InstalledBuild.current,
            )
        } else {
            SolveMetric.solveOne(ref, budget, settings, context.outputDirectory.resolve("report").toFile(), timings)
        }
        val provenanceStarted = timings.start()
        val provenance = record.buildProvenance?.let { build ->
            build.copy(
                harness = ComparisonProvenance.current.retained,
                runtimeOptions = build.runtimeOptions +
                    ("lab.cli.args" to Files.readString(context.outputDirectory.resolve("cli.args"))),
            )
        }
        val reported = record.copy(
            comparisonControls = comparisonControls(case) + buildMap {
                put("sourceHarnessObservation", if (settings.observeSourceHarness) "jvm-mxbeans" else "off")
                provenance?.let { build ->
                    put("runtimeFingerprint", ComparisonProvenance.runtimeFingerprint(build))
                    put("harnessFingerprint", ComparisonProvenance.current.harnessFingerprint)
                    put("libraryFingerprint", ComparisonProvenance.current.libraryFingerprint)
                }
                record.compilerIdentity?.let { compiler ->
                    put(
                        "compilerFingerprint",
                        sha256(compiler.copy(executable = "", standardLibrary = "").toString().toByteArray()),
                    )
                }
            },
            buildProvenance = provenance,
            buildFingerprint = provenance?.fingerprint,
            stats = record.stats + mapOf(
                "labMeasurement" to p.getValue("measurement"),
                "labDebug" to p.getValue("debug"),
            ),
        )
        timings.finish("harnessComparisonProvenanceMs", provenanceStarted)
        // Excludes JVM startup, parent verification and final record encoding and write.
        timings.finish("harnessCaseMs", started)
        return reported.copy(stats = reported.stats + timings.stats())
    }

    internal fun comparisonControls(case: BenchCase): Map<String, String> = buildMap {
        val p = case.parameters
        put("policy", "matched-source-v1")
        put("series", p["comparison-series"] ?: "sdk-v1")
        put("solverSeed", p.getValue("seed"))
        put("compilerSeed", p["compiler-seed"] ?: "1")
        put("solverBudgetMs", p.getValue("timeout-ms"))
        put("compilerTimeoutSeconds", p.getValue("compile-timeout-sec"))
        put("caseTimeoutSeconds", case.resources.timeoutSeconds.toString())
        put("cpus", case.resources.cpus.toString())
        put("memoryMiB", case.resources.memoryMiB.toString())
        for (key in listOf("heap-mib", "gc", "debug", "measurement", "complete-assignment")) {
            put(key, p.getValue(key))
        }
        put("exact", p["exact"] ?: "false")
        put("deadlinePolicy", "cli-inclusive-v1")
        put("sourceStaging", p["source-staging"] ?: "cache")
        put("harnessJfr", p["harness-jfr"] ?: "false")
        put("verbose", p["verbose"] ?: "auto")
        p["jvm-tier"]?.let { put("jvm-tier", it) }
        case.attributes["labInputDigest"]?.let { put("inputDigest", it) }
    }

    internal fun failure(record: SolveRecord): String? = record.stats["loadError"] ?: record.stats["errorMessage"]
        ?: when {
            record.command == "ERROR" -> "CLI solve failed"

            record.stats["exit"]?.toIntOrNull()?.let { it != 0 } == true && "unsupported" !in record.stats &&
                record.stats["killed"] != "hard-timeout" ->
                "CLI exited ${record.stats["exit"]} after publishing its result"

            else -> null
        }

    override fun run(case: BenchCase, context: BenchContext): BenchResult {
        require(case.parameters["input-only"] != "true") {
            "Input-only plans must run through the lab reference backend"
        }
        val report = context.reportPath()
        Files.createDirectories(report)
        val input = context.outputDirectory.resolve("input.json")
        Files.writeString(input, BenchProtocol.json.encodeToString(BenchCase.serializer(), case))
        val environment = LabRuntime.environment(case, context)
        val command = LabRuntime.harnessCommand(case, input, report)
        Files.writeString(report.resolve("harness-command.json"), Reports.json.encodeToString(command))
        var record: SolveRecord? = null
        val error = runCatching {
            LabInputs.verify(case, context)
            val exit = LabRuntime.process(
                context,
                command,
                environment,
            )
            record = takeRecord(report)
            record?.let(::failure) ?: if (exit != 0 || record == null) {
                "CLI adapter failed (exit $exit); inspect solve.log"
            } else {
                null
            }
        }.getOrElse { "CLI adapter failed: ${it.message}" }
        if (case.parameters["harness-jfr"] == "true") HarnessRecording.extract(report)
        val resources = LabRuntime.resourceMetrics(report)
        val artifacts = context.artifacts() + listOf(
            "input.json",
            "runtime.json",
            "cli.args",
            "preflight.args",
            "solve.log",
        )
            .filter { Files.isRegularFile(context.outputDirectory.resolve(it)) }.map { context.artifact(it) }
        return result(case, record, error, resources, artifacts)
    }

    internal fun result(
        case: BenchCase,
        record: SolveRecord?,
        error: String?,
        resources: List<BenchMetric>,
        artifacts: List<BenchArtifact>,
    ): BenchResult = BenchResult(
        case.id,
        if (error == null) BenchStatus.SUCCESS else BenchStatus.FAILED,
        metrics = record?.let(::metrics).orEmpty() + resources,
        artifacts = artifacts,
        details = record?.let { Reports.json.encodeToJsonElement(SolveRecord.serializer(), it) as JsonObject },
        message = error,
    )

    // The result's `details` carry the record, so the hand-off file is removed once read; an unreadable one stays for
    // diagnosis.
    internal fun takeRecord(report: Path): SolveRecord? {
        val file = report.resolve(RECORD_HANDOFF)
        if (!Files.isRegularFile(file)) return null
        val record = Reports.json.decodeFromString<SolveRecord>(Files.readString(file))
        // A file left behind only costs transfer; it must not fail a solved case.
        runCatching { Files.delete(file) }
        return record
    }

    internal fun metrics(record: SolveRecord): List<BenchMetric> = buildList {
        fun time(name: String, value: Long?) {
            value?.let { add(BenchMetric(name, it.toDouble(), "ms", MetricDirection.LOWER)) }
        }
        time("elapsed", record.elapsedMs)
        time("time-to-first-feasible", record.timeToFirstFeasibleMs)
        time("time-to-best", record.timeToBestMs)
        record.objective?.takeIf(Double::isFinite)?.let {
            add(
                BenchMetric(
                    "objective",
                    it,
                    "objective",
                    if (record.maximize) MetricDirection.HIGHER else MetricDirection.LOWER,
                ),
            )
        }
    }
}
