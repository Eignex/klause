package com.eignex.klause.bench.lab

import com.eignex.klause.bench.runner.MZN_RANDOM_SEED
import com.eignex.klause.bench.source.SourceStaging
import com.eignex.klause.lp.bounding.LpConfig
import com.eignex.klause.presolve.PresolveConfig
import com.eignex.lab.bench.BenchResources

internal data class LabSettings(val parameters: Map<String, String>) {
    val selections: List<Map<String, String>> = parameters["selections"]?.let {
        com.eignex.lab.bench.BenchProtocol.json.decodeFromString<List<Map<String, String>>>(it)
    } ?: listOf(parameters.filterKeys { it in SELECTORS }.ifEmpty { mapOf("suite" to "dimacs-core", "name" to "php4") })
    val cpus = (parameters["cpus"] ?: "1").toInt().also { require(it in 1..1024) }
    val timeout = (parameters["timeout-ms"] ?: "10000").toLong().also { require(it in 1..300_000_000) }
    val heap = (
        parameters["heap-mib"]?.toLong()
            ?: parameters["memory-mib"]?.toLong()?.let { minOf(DEFAULT_HEAP_MIB, it - HEADROOM_MIB) }
            ?: DEFAULT_HEAP_MIB
        ).also { require(it in MIN_HEAP_MIB..Int.MAX_VALUE.toLong() - HEADROOM_MIB) }
    val memory = (parameters["memory-mib"]?.toLong() ?: (heap + HEADROOM_MIB))
        .also { require(it in MIN_MEMORY_MIB..Int.MAX_VALUE.toLong()) }
    val compileTimeout = (parameters["compile-timeout-sec"] ?: "60").toInt().also { require(it in 1..3600) }
    val compilerSeed = (parameters["compiler-seed"] ?: MZN_RANDOM_SEED.toString()).toInt().also {
        require(it == MZN_RANDOM_SEED) { "The pinned MiniZinc compiler seed is $MZN_RANDOM_SEED" }
    }
    val repeats = (parameters["repeats"] ?: "1").toInt().also { require(it in 1..10000) }
    val seeds = (parameters["solver-seeds"] ?: "1").split(',').map { it.trim().toLong() }.distinct()
    val engines = (parameters["engines"] ?: "default").split(',').map { it.trim().lowercase() }.distinct()
    val propagationControls = parameters["propagation-controls"]?.toBooleanStrict() ?: false
    val controls = if (propagationControls) listOf("ordinary", "attributed", "historical-table") else listOf("")
    val inputOnly = parameters["input-only"]?.toBooleanStrict() ?: false
    val debug = parameters["debug"]?.toBooleanStrict() ?: true
    val measurement = parameters["measurement"] ?: "none"
    val gc = parameters["gc"] ?: "default"
    val comparisonSeries = parameters["comparison-series"] ?: "sdk-v1"
    val sourceStaging = SourceStaging.parse(parameters["source-staging"] ?: "cache")
    val harnessJfr = parameters["harness-jfr"]?.toBooleanStrict() ?: false
    val wallTimeout = (timeout * 2 + 20_999) / 1000 + 2 * compileTimeout + 120

    init {
        require(selections.isNotEmpty())
        require(!harnessJfr || !inputOnly) { "Harness JFR requires ordinary JVM CLI execution" }
        require(sourceStaging != SourceStaging.CLI || !inputOnly) { "CLI delivery requires ordinary JVM execution" }
        parameters["jvm-tier"]?.let {
            require(!inputOnly && it in setOf("1", "4")) { "jvm-tier must be 1 or 4 on an executing JVM CLI case" }
        }
        require(comparisonSeries.matches(Regex("[a-zA-Z0-9][a-zA-Z0-9._-]{0,79}")))
        if (propagationControls) {
            require(
                !inputOnly && engines.all {
                    it in setOf("cp", "bt", "backtrack", "fixed", "mixed", "portfolio", "pf")
                }
            )
            require("param.propagation-attribution" !in parameters && "param.historical-table-reasons" !in parameters) {
                "propagation-controls owns attribution and historical Table switches"
            }
        }
        require(selections.all { it.isNotEmpty() && it.keys.all { key -> key in SELECTORS } })
        val unknown = parameters.keys.filterNot { it in SELECTORS || it in OPTIONS || it.startsWith("param.") }
        require(unknown.isEmpty()) { "Unknown Klause bench parameters: $unknown" }
        require(engines.all { it in ENGINES }) { "Unknown engine; supported: $ENGINES" }
        require(measurement in setOf("none", "resources", "jfr", "compilation", "compilation+log"))
        require(heap in MIN_HEAP_MIB..memory - HEADROOM_MIB) {
            "heap-mib must reserve $HEADROOM_MIB MiB for harness and native memory"
        }
        require(gc in setOf("default", "serial", "parallel", "g1", "z"))
        require(wallTimeout <= 604800) { "Combined solve and compiler ceilings exceed the lab's seven-day case limit" }
        parameters["exact"]?.toBooleanStrict()
        parameters["verbose"]?.toBooleanStrict()
        parameters["complete-assignment"]?.toBooleanStrict()
        parameters["lp"]?.let { require(runCatching { LpConfig.parse(it) }.isSuccess) { "Invalid LP configuration" } }
        parameters["presolve"]?.let {
            require(runCatching { PresolveConfig.parse(it) }.isSuccess) { "Invalid presolve configuration" }
        }
        for (key in listOf("max", "per-family")) parameters[key]?.let { require(it.toInt() > 0) }
        parameters["seed"]?.toLong()
        parameters.filterKeys { it.startsWith("param.") }.forEach { (key, value) ->
            require(key !in setOf("param.source-validation", "param.source-validation-gzip")) {
                "$key is a lab control; use bench.sourceValidation outside bench.request.parameters"
            }
            require(key.removePrefix("param.").matches(Regex("[A-Za-z][A-Za-z0-9_.-]*")) && value.isNotBlank())
            require(value.none(Char::isISOControl))
        }
    }

    /**
     * A case whose inputs include this machine's staged MiniZinc compiler ([compilerStaged]) runs only on its
     * platform, because the plan pins that platform's binaries. Every other case runs wherever the lab places it.
     */
    fun resources(compilerStaged: Boolean = true) = BenchResources(
        cpus,
        memory,
        wallTimeout,
        requiredTags = if (inputOnly || !compilerStaged) emptySet() else runtimeTags(),
    )

    fun caseParameters(engine: String, seed: Long, control: String = ""): Map<String, String> =
        parameters.filterKeys(::passedThrough) + mapOf(
            "input-only" to inputOnly.toString(),
            "engine" to engine,
            "seed" to seed.toString(),
            "timeout-ms" to timeout.toString(),
            "compile-timeout-sec" to compileTimeout.toString(),
            "compiler-seed" to compilerSeed.toString(),
            "comparison-series" to comparisonSeries,
            "source-staging" to sourceStaging.key,
            "harness-jfr" to harnessJfr.toString(),
            "debug" to debug.toString(),
            "measurement" to measurement,
            "heap-mib" to heap.toString(),
            "gc" to gc,
            "complete-assignment" to (parameters["complete-assignment"] ?: "false"),
        ) + if (control.isEmpty()) {
            emptyMap()
        } else {
            mapOf(
                "param.propagation-attribution" to (control != "ordinary").toString(),
                "param.historical-table-reasons" to (control == "historical-table").toString(),
            )
        }

    companion object {
        // The planner copies these verbatim into every case's parameters.
        internal fun passedThrough(key: String): Boolean = key.startsWith("param.") || key in PASSED_THROUGH

        internal fun runtimeTags(
            os: String = System.getProperty("os.name"),
            arch: String = System.getProperty("os.arch"),
        ): Set<String> {
            val platform = when {
                os.startsWith("Mac") -> "mac"
                os == "Linux" -> "linux"
                else -> error("Unsupported lab platform: $os")
            }
            val architecture = when (arch) {
                "aarch64", "arm64" -> "arm64"
                "amd64", "x86_64" -> "x86_64"
                else -> error("Unsupported lab architecture: $arch")
            }
            return setOf("platform:$platform", "arch:$architecture")
        }

        private const val DEFAULT_HEAP_MIB = 2560L
        private const val MIN_HEAP_MIB = 512L
        private const val HEADROOM_MIB = 512L
        private const val MIN_MEMORY_MIB = MIN_HEAP_MIB + HEADROOM_MIB
        private val PASSED_THROUGH = setOf("lp", "presolve", "exact", "verbose", "jvm-tier")
        val SELECTORS = setOf("suite", "set", "name", "category", "tag", "kind", "per-family", "seed", "max", "balance")
        private val OPTIONS = setOf(
            "input-only", "selections", "engines", "solver-seeds", "repeats", "cpus", "memory-mib", "timeout-ms", "lp",
            "presolve", "exact", "debug", "verbose", "measurement", "heap-mib", "gc", "compile-timeout-sec",
            "complete-assignment", "propagation-controls", "compiler-seed", "comparison-series",
            "source-staging", "harness-jfr", "jvm-tier",
        )
        private val ENGINES = setOf(
            "default", "fixed", "backtrack", "bt", "cp", "localsearch", "ls", "local-search",
            "mixed", "portfolio", "pf", "alns", "lns", "hybrid-lns",
        )
    }
}
