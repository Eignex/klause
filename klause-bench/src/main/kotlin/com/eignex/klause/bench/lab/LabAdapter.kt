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
import com.eignex.klause.bench.source.CorpusCache
import com.eignex.klause.bench.source.CorpusFetcher
import com.eignex.klause.bench.source.CorpusFiles
import com.eignex.klause.bench.source.MpsRelaxation
import com.eignex.klause.bench.source.SourceStaging
import com.eignex.klause.bench.target.SelectedProblem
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
        tune = p.filterKeys { it.startsWith("tune.") }.toSortedMap().map { (k, v) -> "${k.removePrefix("tune.")}=$v" },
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
    System.getenv("LAB_DECLARED_TREES")?.let { System.setProperty("klause.bench.declaredTrees", it) }
    System.getenv("LAB_MATERIALIZE_INPUTS")?.let { System.setProperty("klause.bench.materializeInputs", it) }
    System.getenv("LAB_MATERIALIZE_INPUTS_FILE")?.let {
        System.setProperty("klause.bench.materializeInputsFile", it)
    }
    System.setProperty("klause.bench.cache", "false")
}

internal object KlauseLabSuite : BenchSuite {
    // The report file through which the solve subprocess hands its record to run.
    internal const val RECORD_HANDOFF = "solve-record.json"

    override fun describe() = BenchDescriptor(
        "klause-bench",
        "Frozen catalog workloads and installed CLI solve records",
    )

    override fun plan(request: BenchRequest): List<BenchCase> = CorpusCache.Batch(CorpusFetcher::cache).use { batch ->
        plan(request) { ref, inputOnly -> LabInputs.resolve(ref, inputOnly, batch) }
    }

    private class CaseExpansion(
        val suffix: String,
        val comparisonSuffix: String,
        val seedText: String,
        val repeatText: String,
        val parameters: Map<String, String>,
    )

    internal fun plan(
        request: BenchRequest,
        resolveInputs: (ProblemRef, Boolean) -> List<BenchInput>,
    ): List<BenchCase> {
        val settings = LabSettings(request.parameters)
        val selected = selectDistinctProblems(settings)
        val resolvedInputs = Array<List<BenchInput>?>(selected.size) { index ->
            val ref = checkNotNull(selected[index]).ref
            require(ref.source !is ProblemSource.InCode) { "Lab subprocess solves require file-backed inputs" }
            resolveInputs(ref, settings.inputOnly)
        }
        val parametersByVariant = HashMap<Pair<String, Long>, Map<String, String>>()
        val expansions = settings.expand { engine, variant, seed, repeat ->
            CaseExpansion(
                suffix = "/$engine/$seed/$repeat",
                comparisonSuffix = "/$variant$seed/$repeat",
                seedText = seed.toString(),
                repeatText = repeat.toString(),
                parameters = parametersByVariant.getOrPut(engine to seed) { settings.caseParameters(engine, seed) },
            )
        }
        val budgetMs = settings.timeout.toString()
        val plainResources = settings.resources(compilerStaged = false)
        val compilerResources by lazy { settings.resources(compilerStaged = true) }
        val compilerTrees = mutableMapOf<Path, String>()
        val declaredFeatureCache = HashMap<Pair<Format, String>, Map<String, String>>()
        val cases = ArrayList<BenchCase>(selected.size * expansions.size)
        for (index in selected.indices) {
            val item = checkNotNull(selected[index])
            val inputs = checkNotNull(resolvedInputs[index])
            // Release per-problem descriptors as cases materialize so large reference plans stay bounded.
            selected[index] = null
            resolvedInputs[index] = null
            val trees = LabInputs.treeHashes(inputs, compilerTrees)
            val collection = collectionOf(item.ref)
            val features = declaredFeatures(item.ref, collection, inputs, declaredFeatureCache)
            val resources = if (inputs.any { it.role == "compiler" }) compilerResources else plainResources
            appendCases(cases, item, inputs, trees, collection, features, resources, budgetMs, expansions)
        }
        return cases
    }

    private fun selectDistinctProblems(settings: LabSettings): Array<SelectedProblem?> {
        val seen = HashSet<Pair<String, String>>()
        val selectedProblems = ArrayList<SelectedProblem>()
        for (selection in settings.selections) {
            val matched = KlauseCli.selectProblems(selection)
            require(matched.isNotEmpty()) { "No problems match selection: $selection" }
            for (problem in matched) {
                if (seen.add(problem.suite to problem.ref.name)) selectedProblems.add(problem)
            }
        }
        require(selectedProblems.isNotEmpty()) { "Selection matched no problems" }
        return Array(selectedProblems.size) { selectedProblems[it] }
    }

    @Suppress("LongParameterList")
    private fun appendCases(
        cases: MutableList<BenchCase>,
        item: SelectedProblem,
        inputs: List<BenchInput>,
        trees: Map<String, String>,
        collection: String,
        features: Map<String, String>,
        resources: BenchResources,
        budgetMs: String,
        expansions: List<CaseExpansion>,
    ) {
        val ref = item.ref
        val basePrefix = "${item.suite}/${ref.name}"
        val family = ref.family ?: ref.name.substringBefore('/')
        val formatName = ref.format.name
        val categoryName = ref.category.name
        val expectedText = ref.expected.toString()
        val tagsText = when (ref.tags.size) {
            0 -> ""
            1 -> ref.tags.first()
            else -> ref.tags.sorted().joinToString(",")
        }
        for (expansion in expansions) {
            val comparisonKey = basePrefix + expansion.comparisonSuffix
            val attributes = buildMap(trees.size + features.size + 16) {
                if (trees.isNotEmpty()) putAll(trees)
                if (features.isNotEmpty()) putAll(features)
                put("suite", item.suite)
                put("comparisonKey", comparisonKey)
                put("pairKey", comparisonKey)
                put("seed", expansion.seedText)
                put("budgetMs", budgetMs)
                put("problem", ref.name)
                put("collection", collection)
                put("family", family)
                put("format", formatName)
                put("category", categoryName)
                put("license", ref.license)
                put("expected", expectedText)
                put("tags", tagsText)
                put("recordSchema", "solver-v1")
                put("repeat", expansion.repeatText)
                put("validationPolicy", "reported-result-v1")
                if (ref.source is ProblemSource.MpsRelaxation) put("mpsTransform", "relaxation")
            }
            cases.add(
                BenchCase(
                    basePrefix + expansion.suffix,
                    expansion.parameters,
                    resources,
                    inputs = inputs,
                    attributes = attributes,
                ),
            )
        }
    }

    internal fun declaredFeatures(
        ref: ProblemRef,
        collection: String,
        inputs: List<BenchInput>,
        declaredCache: MutableMap<Pair<Format, String>, Map<String, String>>? = null,
    ): Map<String, String> {
        val key = ref.format to collection
        declaredCache?.get(key)?.let { return it }
        InstanceClassifier.classifyDeclared(ref.format, collection)?.let { features ->
            val attrs = features.attributes()
            declaredCache?.put(key, attrs)
            return attrs
        }
        CommittedCorpusFeatures.lookup(ref, collection, inputs)?.let { entry ->
            return featureAttributes(entry.structure, entry.logic, entry.themes)
        }
        return classifyLocal(ref, inputs)?.attributes().orEmpty()
    }

    private fun InstanceFeatures.attributes() = featureAttributes(structure, logic, themes)

    private fun featureAttributes(structure: String, logic: String, themes: Set<String>) = buildMap {
        if (structure.isNotEmpty()) put("structure", structure)
        if (logic.isNotEmpty()) put("logic", logic)
        if (themes.isNotEmpty()) put("themes", themes.sorted().joinToString(","))
    }

    // Classifies local repo fixtures and already-materialized inputs without touching the network.
    private fun classifyLocal(ref: ProblemRef, inputs: List<BenchInput>): InstanceFeatures? {
        fun unwrap(source: ProblemSource): ProblemSource = when (source) {
            is ProblemSource.MpsFeasibility -> unwrap(source.source)
            is ProblemSource.MpsRelaxation -> unwrap(source.source)
            else -> source
        }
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
        var tempTransformDir: Path? = null
        val modelSource = resolveModelSource(case, context, includes) {
            Files.createTempDirectory("klause-mps-relaxation").also { tempTransformDir = it }.toFile()
        }
        val ref = ProblemRef(
            case.attributes.getValue("problem"),
            Format.valueOf(case.attributes.getValue("format")),
            modelSource,
            Category.valueOf(case.attributes.getValue("category")),
            Expected.Unknown,
            data = case.inputs.singleOrNull { it.role == "data" }?.let(::source),
        )
        val p = case.parameters
        System.setProperty("klause.bench.mzn.timeoutSec", p.getValue("compile-timeout-sec"))
        val settings = case.cliSettings(context, observeSourceHarness = p.getValue("debug").toBooleanStrict())
        val budget = Budget(p.getValue("timeout-ms").toLong())
        timings.finish("harnessInputSetupMs", inputStarted)
        val record = try {
            if (ref.format == Format.JSON_SCHEMA) {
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
        } finally {
            tempTransformDir?.toFile()?.deleteRecursively()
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
                provenance?.let { putAll(ComparisonProvenance.current.controls(it)) }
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
        case.attributes["mpsTransform"]?.let { put("mpsTransform", it) }
        case.attributes["labInputDigest"]?.let { put("inputDigest", it) }
    }

    internal fun resolveModelSource(
        case: BenchCase,
        context: BenchContext,
        includes: List<File>,
        transformDirectory: () -> File,
    ): ProblemSource.Prepared {
        val model = ProblemSource.Prepared(
            LabInputs.path(case.inputs.single { it.role == "model" }, context).toFile(),
            includes = includes,
        )
        return when (val transform = case.attributes["mpsTransform"]) {
            null -> model
            "relaxation" -> ProblemSource.Prepared(
                MpsRelaxation.resolve(model.file, transformDirectory()),
                includes = includes,
            )
            else -> error("Unsupported MPS transform: $transform")
        }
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
