package com.eignex.klause.bench.lab

import com.eignex.klause.bench.metric.SolverInvocation
import com.eignex.klause.bench.runner.Budget
import com.eignex.klause.bench.runner.MZN_RANDOM_SEED
import com.eignex.klause.bench.source.SourceStaging
import com.eignex.klause.lp.bounding.LpConfig
import com.eignex.klause.presolve.PresolveConfig
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.source.ExecutionOption
import com.eignex.klause.solver.source.ExecutionOptions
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
    val inputOnly = parameters["input-only"]?.toBooleanStrict() ?: false
    val debug = parameters["debug"]?.toBooleanStrict() ?: true
    val measurement = parameters["measurement"] ?: "none"
    val gc = parameters["gc"] ?: "default"
    val comparisonSeries = parameters["comparison-series"] ?: "sdk-v1"
    val sourceStaging = SourceStaging.parse(parameters["source-staging"] ?: "cache")
    val harnessJfr = parameters["harness-jfr"]?.toBooleanStrict() ?: false
    val wallTimeout = (Budget(timeout).hardTimeoutMs + 999) / 1000 + 2 * compileTimeout + 120

    init {
        require(selections.isNotEmpty())
        require(!harnessJfr || !inputOnly) { "Harness JFR requires ordinary JVM CLI execution" }
        require(sourceStaging != SourceStaging.CLI || !inputOnly) { "CLI delivery requires ordinary JVM execution" }
        parameters["jvm-tier"]?.let {
            require(!inputOnly && it in setOf("1", "4")) { "jvm-tier must be 1 or 4 on an executing JVM CLI case" }
        }
        require(comparisonSeries.matches(Regex("[a-zA-Z0-9][a-zA-Z0-9._-]{0,79}")))
        require(selections.all { it.isNotEmpty() && it.keys.all { key -> key in SELECTORS } })
        val unknown = parameters.keys.filterNot {
            it in SELECTORS || it in OPTIONS || it.startsWith("param.") || it.startsWith("tune.")
        }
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
            checkSolverParameter(key.removePrefix("param."), value)
        }
        val tunePairs = parameters.filterKeys { it.startsWith("tune.") }.toSortedMap().map { (key, value) ->
            val spec = key.removePrefix("tune.")
            require(spec.matches(Regex("[a-z][a-z0-9-]*\\.[a-z][a-z0-9-]*")) && value.isNotBlank()) {
                "Invalid tune parameter: $key=$value"
            }
            require(value.none(Char::isISOControl)) { "Invalid tune parameter value for $key" }
            "$spec=$value"
        }
        if (tunePairs.isNotEmpty()) {
            val failure = runCatching { ExecutionOptions().withTuning(tunePairs) }.exceptionOrNull()
            require(failure == null) { "Invalid tuning override: ${failure?.message}" }
        }
    }

    // One case per engine, seed and repetition. The variant names the engine only when several are compared.
    inline fun <T> expand(case: (engine: String, variant: String, seed: Long, repeat: Int) -> T): List<T> =
        engines.flatMap { engine ->
            val variant = if (engines.size > 1) "$engine/" else ""
            seeds.flatMap { seed -> (0 until repeats).map { case(engine, variant, seed, it) } }
        }

    // A case whose inputs include this machine's staged MiniZinc compiler (`compilerStaged`) runs only on its
    // platform, because the plan pins that platform's binaries. Every other case runs wherever the lab places it.
    fun resources(compilerStaged: Boolean = true) = BenchResources(
        cpus,
        memory,
        wallTimeout,
        requiredTags = if (inputOnly || !compilerStaged) emptySet() else runtimeTags(),
    )

    fun caseParameters(engine: String, seed: Long): Map<String, String> =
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
        )

    companion object {
        // The planner copies these verbatim into every case's parameters.
        internal fun passedThrough(key: String): Boolean =
            key.startsWith("param.") || key.startsWith("tune.") || key in PASSED_THROUGH

        // The three kinds of `param.*` key. A misspelled one would otherwise fail in every case instead of here.
        private fun checkSolverParameter(name: String, value: String) {
            val option = ExecutionOption.entries.firstOrNull { it.id == name }
            if (option == null) {
                require(name in SolverInvocation.sourcePolicyFlags || name.startsWith(ROOT_MULTIPLIER_PREFIX)) {
                    "Unknown solver parameter: param.$name"
                }
                return
            }
            // `auto` leaves the choice to the solver, so an option that offers it has no value to parse.
            if (value.equals("auto", ignoreCase = true) && "auto" in option.valueType.split('|')) return
            val failure = runCatching { option.parse(value) }.exceptionOrNull()
            require(failure == null) { "Invalid solver parameter: ${failure?.message}" }
        }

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

        // Settings that `RootMultiplierAdapter` reads itself.
        private const val ROOT_MULTIPLIER_PREFIX = "multiplier-"
        private const val DEFAULT_HEAP_MIB = 2560L
        private const val MIN_HEAP_MIB = 512L
        private const val HEADROOM_MIB = 512L
        private const val MIN_MEMORY_MIB = MIN_HEAP_MIB + HEADROOM_MIB
        private val PASSED_THROUGH = setOf("lp", "presolve", "exact", "verbose", "jvm-tier")
        val SELECTORS = setOf("suite", "set", "name", "category", "tag", "kind", "per-family", "seed", "max", "balance")
        private val OPTIONS = setOf(
            "input-only", "selections", "engines", "solver-seeds", "repeats", "cpus", "memory-mib", "timeout-ms", "lp",
            "presolve", "exact", "debug", "verbose", "measurement", "heap-mib", "gc", "compile-timeout-sec",
            "complete-assignment", "compiler-seed", "comparison-series",
            "source-staging", "harness-jfr", "jvm-tier",
        )

        // `default` passes no engine, so the CLI picks its own.
        private val ENGINES = setOf("default") + FiniteEngine.entries.flatMap { it.acceptedNames }
    }
}
