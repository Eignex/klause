package com.eignex.klause.bench.target

import com.eignex.klause.bench.catalog.Catalog
import com.eignex.klause.bench.catalog.Category
import com.eignex.klause.bench.catalog.ProblemSets
import com.eignex.klause.bench.lab.LabSettings
import com.eignex.klause.bench.metric.InstalledBuild
import com.eignex.klause.bench.metric.InstanceClassifier
import com.eignex.klause.bench.metric.SolveMetric
import com.eignex.klause.bench.metric.SolveRecord
import com.eignex.klause.bench.metric.SolverInvocation
import com.eignex.klause.bench.report.Reports
import com.eignex.klause.bench.runner.Budget
import com.eignex.klause.bench.runner.MZN_COMPATIBILITY_POLICY
import com.eignex.klause.bench.runner.MiniZincCompatibility
import com.eignex.klause.bench.source.CorpusCache
import com.eignex.klause.bench.source.CorpusFetcher
import com.eignex.klause.bench.source.CorpusFiles
import com.eignex.klause.bench.source.CorpusUnavailable
import com.eignex.klause.bench.source.ProblemKind
import com.eignex.klause.solver.plan.FiniteEngine
import kotlinx.serialization.json.add
import kotlinx.serialization.json.buildJsonObject
import kotlinx.serialization.json.encodeToJsonElement
import kotlinx.serialization.json.put
import kotlinx.serialization.json.putJsonArray
import java.io.File
import java.time.Instant
import java.time.temporal.ChronoUnit
import kotlin.system.exitProcess

/** Bench commands klause-lab runs: `select`, `solve-one`, `provenance` and `corpus`. */
object BenchCli {
    private const val MIB = 1024L * 1024

    private const val MIB_COLUMN_WIDTH = 14

    /** CLI entry point dispatching bench subcommands. */
    @JvmStatic
    fun main(args: Array<String>) {
        try {
            dispatch(args)
        } catch (failure: CorpusUnavailable) {
            System.err.println("${failure.message}: ${failure.cause?.javaClass?.simpleName}")
            exitProcess(75)
        }
    }

    private fun dispatch(args: Array<String>) {
        when (val cmd = args.firstOrNull() ?: "list") {
            "list", "--list", "help", "--help" -> if (args.size > 1) listProblems(args[1]) else printListing()

            "select" -> printSelection(args.drop(1))

            "solve-one" -> solveOne(args.drop(1))

            "provenance" -> {
                val output = args.drop(1).singleOrNull()?.takeIf { it.startsWith("out=") }?.substringAfter('=')
                require(!output.isNullOrBlank()) { "Use provenance out=<file>" }
                InstalledBuild.writeManifest(File(output))
            }

            "corpus" -> corpus(args.drop(1))

            else ->
                error(
                    "unknown command '$cmd' " +
                        "(commands: select, solve-one, provenance, corpus, list)",
                )
        }
    }

    // `compress` is safe to interrupt and re-run.
    private fun corpus(args: List<String>) {
        when (args.firstOrNull()) {
            "compress" -> corpusCompress(args.getOrNull(1)?.let { File(it) } ?: CorpusFetcher.cacheRoot)
            "gc" -> corpusGc()
            "status" -> printCorpusStatus(CorpusFetcher.cache())
            else -> error("usage: corpus compress [<dir>] | corpus gc | corpus status")
        }
    }

    private fun corpusCompress(root: File) {
        require(root.isDirectory) { "no corpus directory at $root" }
        println("=== corpus compress: $root ===")
        val done = CorpusFiles.compressTree(root, ::println)
        CorpusFetcher.cache().recordSizesUnder(root)
        println(
            "compressed ${done.files} instance(s): ${done.plainBytes / MIB} MiB -> ${done.packedBytes / MIB} MiB",
        )
    }

    private fun corpusGc() {
        val cap = CorpusCache.configuredCapBytes()
        println("=== corpus gc: ${CorpusFetcher.cacheRoot} (cap ${cap?.let { "${it / MIB} MiB" } ?: "off"}) ===")
        val cache = CorpusFetcher.cache()
        val evicted = cache.enforce().evicted
        evicted.forEach { println("evicted ${it.id} (${it.bytes / MIB} MiB)") }
        println("evicted ${evicted.size} collection(s)")
        printCorpusStatus(cache)
    }

    private fun printCorpusStatus(cache: CorpusCache) {
        val entries = cache.collections()
        for (e in entries.asReversed()) {
            val used = Instant.ofEpochMilli(e.lastUsedMillis).truncatedTo(ChronoUnit.SECONDS)
            println("${mibColumn(e.bytes)}  $used  ${e.id}")
        }
        println("${mibColumn(entries.sumOf { it.bytes })}  total, ${entries.size} collection(s)")
    }

    private fun mibColumn(bytes: Long): String = "${bytes / MIB} MiB".padStart(MIB_COLUMN_WIDTH)

    // Resolving a dynamic suite fetches its collection. `files=true` materializes plain model and data files and
    // MiniZinc includeDirs, so a runner outside the bench can solve the instance.
    private fun printSelection(filterArgs: List<String>) {
        val f = filterArgs.filter { "=" in it }.associate { it.substringBefore('=') to it.substringAfter('=') }
        val features = f["features"] == "true"
        val files = f["files"] == "true"
        val changedCollections = HashSet<String>()
        for (selected in selectProblems(f)) {
            val line = buildJsonObject {
                put("suite", selected.suite)
                put("problem", selected.ref.name)
                put("collection", collectionOf(selected.ref))
                put("family", selected.family.substringAfter(':'))
                put("format", selected.ref.format.name)
                put("category", selected.ref.category.name)
                if (selected.suite == "mzn-bench-compatible-v1" && f["set"] == null) {
                    put("selectionPolicy", MZN_COMPATIBILITY_POLICY)
                    put("compilerIdentity", Reports.json.encodeToJsonElement(MiniZincCompatibility.compiler))
                }
                if (files) {
                    val model = CorpusFetcher.resolve(selected.ref.source)
                    val data = selected.ref.data?.let(CorpusFetcher::resolve)
                    put("model", CorpusFiles.unpack(model).absolutePath)
                    data?.let { put("data", CorpusFiles.unpack(it).absolutePath) }
                    if (CorpusFiles.isCompressed(model) || data?.let(CorpusFiles::isCompressed) == true) {
                        changedCollections += collectionOf(selected.ref)
                    }
                    putJsonArray("includeDirs") {
                        CorpusFetcher.includeDirs(selected.ref.source).forEach { add(it.absolutePath) }
                    }
                }
                if (features) {
                    InstanceClassifier.classify(selected.ref)?.let { feat ->
                        put("structure", feat.structure)
                        put("logic", feat.logic)
                        putJsonArray("themes") { feat.themes.sorted().forEach { add(it) } }
                    }
                }
            }
            println(line)
        }
        val cache = CorpusFetcher.cache()
        for (collection in changedCollections) if (cache.isPresent(collection)) cache.recordSize(collection)
    }

    // The suite resolves uncapped, so any instance a selection could name is found. Exits non-zero only for an unknown
    // problem; a load or solve failure still writes its record. Unknown keys are ignored.
    private fun solveOne(args: List<String>) {
        val f = args.filter { "=" in it }.associate { it.substringBefore('=') to it.substringAfter('=') }
        val suite = requireNotNull(f["suite"]) { "solve-one needs suite=<id>" }
        val name = requireNotNull(f["problem"]) { "solve-one needs problem=<name>" }
        val out = requireNotNull(f["out"]) { "solve-one needs out=<dir>" }
        val ref = Catalog.uncapped(suite).problems.singleOrNull { it.name == name }
            ?: error("no problem '$name' in suite '$suite'")
        val settings = SolverInvocation.Settings(
            engine = f["engine"]?.let(::parseEngine),
            processors = f["processors"]?.toIntOrNull(),
            seed = f["solver-seed"]?.toLongOrNull() ?: SolverInvocation.DEFAULT_SEED,
            params = args.filter { it.startsWith("param=") }.map { it.substringAfter('=') },
            tune = args.filter { it.startsWith("tune=") }.map { it.substringAfter('=') },
            lp = f["lp"],
            presolve = f["presolve"],
            exact = f["exact"]?.toBooleanStrict() ?: false,
            captureDirectory = File(out, "diagnostics").takeIf {
                args.any { argument -> argument.startsWith("param=portfolio-work=") }
            },
            completeAssignment = f["complete-assignment"]?.toBooleanStrict() ?: false,
        )
        val budget = f["timeout"]?.toLongOrNull()?.let { Budget(it) } ?: Budget()
        val record = SolveMetric.solveOne(ref, budget, settings, File(out))
        File(out, "${Reports.fileStem(ref.name)}.json")
            .writeText(Reports.json.encodeToString(SolveRecord.serializer(), record))
        println("${record.problem}: feasible=${record.feasible} objective=${record.objective} proven=${record.proven}")
    }

    private fun parseEngine(name: String): String = FiniteEngine.of(name)?.shortId
        ?: error("engine must be ${engineLabels()}, got '$name'")

    private fun engineLabels(): String = FiniteEngine.entries.joinToString("|") { it.shortId }

    // Dynamic suites resolve uncapped, so per-family sampling uses each provider's own family key; a suite's default
    // cap applies only when `per-family` is unset. Families are counted per suite. `kind` is checked only on instances
    // a cap reaches, so a capped selection does not read every source of a large corpus.
    internal fun selectProblems(f: Map<String, String>): List<SelectedProblem> {
        val suiteIds = f["suite"]?.split(",")?.map { it.trim() }?.flatMap { expandSuiteIds(it) }
            ?: Catalog.suites.map { it.id }
        var candidates = f["set"]?.let { sets ->
            setProblems(
                sets.split(",").map { it.trim() },
                f["suite"]?.let { suiteIds.toSet() },
            )
        }
            ?: suiteIds.flatMap { id ->
                val default = Catalog.defaultPerFamily(id)
                Catalog.uncapped(id).problems.map { SelectedProblem(id, it, default) }
            }
        f["category"]?.split(",")?.map { Category.valueOf(it.trim().uppercase()) }?.toSet()?.let { cats ->
            candidates = candidates.filter { it.ref.category in cats }
        }
        f["tag"]?.split(",")?.map { it.trim() }?.toSet()?.let { tags ->
            candidates = candidates.filter { it.ref.tags.any { t -> t in tags } }
        }
        // Comma-separated name patterns are ORed; each is a substring or * glob.
        f["name"]?.split(",")?.map { it.trim() }?.filter { it.isNotEmpty() }?.let { pats ->
            candidates = candidates.filter { c -> pats.any { matches(it, c.ref.name) } }
        }
        val wantCop = f["kind"]?.let(::parseKind)
        val balanceFormats = when (f["balance"]?.lowercase()) {
            null -> false
            "format" -> true
            else -> error("balance must be 'format', got '${f["balance"]}'")
        }
        val selected = BenchSelection.select(
            candidates,
            perFamily = f["per-family"]?.toIntOrNull(),
            seed = f["seed"]?.toLongOrNull(),
            maxInstances = f["max"]?.toIntOrNull(),
            balanceFormats = balanceFormats,
            compatible = { candidate ->
                f["set"] != null || candidate.suite != "mzn-bench-compatible-v1" || compatible(candidate)
            },
            accept = { wantCop == null || ProblemKind.isCop(it) == wantCop },
        )
        val shard = f["shard"]?.let(LabSettings::parseShard) ?: return selected
        val (shardIndex, shardCount) = shard
        return selected.filterIndexed { index, _ -> index % shardCount == shardIndex - 1 }
    }

    private fun compatible(candidate: SelectedProblem): Boolean =
        MiniZincCompatibility.admit(candidate.suite, candidate.ref)

    // A set is selected whole: no suite's default per-family cap applies, only an explicit `per-family`.
    private fun setProblems(names: List<String>, suites: Set<String>?): List<SelectedProblem> {
        val entries = ProblemSets.load(names).filter { suites == null || it.suite in suites }
        val bySuite = entries.groupBy { it.suite }.mapValues { (id, members) ->
            Catalog.named(id, members.map { it.problem }).associateBy { it.name }
        }
        val missing = entries.filter { bySuite.getValue(it.suite)[it.problem] == null }
        require(missing.isEmpty()) {
            "${missing.size} set problems are in no suite, first ${missing.take(
                3,
            ).joinToString { "${it.suite}/${it.problem}" }}"
        }
        return entries.map { SelectedProblem(it.suite, bySuite.getValue(it.suite).getValue(it.problem)) }
    }

    private fun parseKind(kind: String): Boolean = when (kind.lowercase()) {
        "cop", "opt", "optimization" -> true
        "csp", "sat", "satisfaction" -> false
        else -> error("kind must be cop|csp, got '$kind'")
    }

    private fun expandSuiteIds(token: String): List<String> = when (token) {
        "core" -> Targets.IN_PROCESS_CORE
        else -> listOf(token)
    }

    private fun matches(pattern: String, name: String): Boolean = if ('*' in pattern) {
        // Regex.escape wraps in \Q…\E, so escape each literal segment rather than the whole pattern.
        val rx = pattern.split('*').joinToString(".*") { Regex.escape(it) }
        Regex("^$rx$").containsMatchIn(name)
    } else {
        name.contains(pattern)
    }

    private fun listProblems(suite: String) {
        val s = Catalog.suite(suite)
        println("=== suite '${s.id}' — ${s.problems.size} problems ===")
        s.problems.forEach { println("  ${it.name.padEnd(28)} [${it.format}/${it.category}] expected=${it.expected}") }
    }

    private fun printListing() {
        println("Suites:")
        for (s in Catalog.suites) println("  ${s.id.padEnd(22)} ${s.problems.size} problems — ${s.description}")
        for (d in Catalog.dynamicSuites) println("  ${d.id.padEnd(22)} (discovered) — ${d.description}")
        println(
            """
            |
            |Usage:
            |  bench select [filters…]               the selection as JSON lines (suite, problem, collection, …)
            |  bench solve-one suite= problem= out=<dir> […]   solve one instance with klause-cli, writing its record
            |  bench provenance out=<file>           capture installed build/runtime once for immutable campaigns
            |  bench corpus compress [<dir>]         zstd-compress the plain instances in the corpus cache, in place
            |  bench corpus gc | corpus status       apply the corpus cache cap, or list the cached collections
            |  bench list [<suite>]                  list suites, or problems in a suite
            |
            |select:    suite=a,b (suite=core = in-process core) set=a,b kind=cop|csp category=SAT,OPTIMIZATION
            |           tag=… name=<glob>[,…] (comma=OR) per-family=N max=N seed=N balance=format
            |           files=true (model/data/includeDirs) features=true (structure/logic/themes)
            |solve-one: engine=${engineLabels()} processors=N solver-seed=N timeout=<ms>
            |           lp=off|conservative|default|aggressive[±id] presolve=off|conservative|default|aggressive[,±pass]
            |           param=key=value (repeatable CLI setting) exact=true (klause-cli --exact)
            |
            |Experiments, comparisons, references, witness checks and profiling run through klause-lab.
            """.trimMargin(),
        )
    }
}
