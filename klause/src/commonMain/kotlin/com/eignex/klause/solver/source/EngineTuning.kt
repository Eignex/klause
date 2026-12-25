package com.eignex.klause.solver.source

import com.eignex.klause.bnb.BnbTuning
import com.eignex.klause.config.pipelineConfigError

// Reflection-free KMP parser and registry for internal `--tune <engine>.<key>=<value>` overrides.
// Parses once at plan construction via `.copy(...)` and stays hidden from the public `ExecutionOption` surface.
internal class TuningField<T>(
    val key: String,
    private val applyValue: (T, String, String) -> T,
) {
    fun apply(current: T, engine: String, rawValue: String): T = applyValue(current, engine, rawValue)
}

internal class TuningSchema<T>(
    val engine: String,
    val default: T,
    fields: List<TuningField<T>>,
) {
    private val byKey: Map<String, TuningField<T>> = LinkedHashMap<String, TuningField<T>>(fields.size * 2).apply {
        for (field in fields) {
            check(put(field.key, field) == null) { "duplicate tuning schema key `$engine.${field.key}`" }
        }
    }

    val keys: Set<String> get() = byKey.keys

    fun apply(current: T, key: String, rawValue: String): T {
        val field = byKey[key] ?: pipelineConfigError(
            "unknown tuning key `$engine.$key`; valid keys for `$engine`: ${byKey.keys.sorted().joinToString()}",
        )
        return field.apply(current, engine, rawValue)
    }
}

internal fun <T> intTuningField(
    key: String,
    min: Int = Int.MIN_VALUE,
    max: Int = Int.MAX_VALUE,
    update: (T, Int) -> T,
): TuningField<T> = TuningField(key) { current, engine, raw ->
    val parsed = raw.toIntOrNull()
        ?: pipelineConfigError("tuning `$engine.$key` expects an integer, got `$raw`")
    if (parsed < min || parsed > max) {
        pipelineConfigError("tuning `$engine.$key` expects an integer in [$min, $max], got `$parsed`")
    }
    update(current, parsed)
}

internal fun <T> longTuningField(
    key: String,
    min: Long = Long.MIN_VALUE,
    max: Long = Long.MAX_VALUE,
    update: (T, Long) -> T,
): TuningField<T> = TuningField(key) { current, engine, raw ->
    val parsed = raw.toLongOrNull()
        ?: pipelineConfigError("tuning `$engine.$key` expects an integer, got `$raw`")
    if (parsed < min || parsed > max) {
        pipelineConfigError("tuning `$engine.$key` expects an integer in [$min, $max], got `$parsed`")
    }
    update(current, parsed)
}

internal fun <T> doubleTuningField(
    key: String,
    min: Double = Double.NEGATIVE_INFINITY,
    max: Double = Double.POSITIVE_INFINITY,
    minInclusive: Boolean = true,
    maxInclusive: Boolean = true,
    update: (T, Double) -> T,
): TuningField<T> = TuningField(key) { current, engine, raw ->
    val parsed = raw.toDoubleOrNull()?.takeIf(Double::isFinite)
        ?: pipelineConfigError("tuning `$engine.$key` expects a finite number, got `$raw`")
    val normalized = if (parsed == 0.0) 0.0 else parsed
    val lowOk = if (minInclusive) normalized >= min else normalized > min
    val highOk = if (maxInclusive) normalized <= max else normalized < max
    if (!lowOk || !highOk) {
        val lo = if (minInclusive) "[" else "("
        val hi = if (maxInclusive) "]" else ")"
        pipelineConfigError("tuning `$engine.$key` expects a finite number in $lo$min, $max$hi, got `$raw`")
    }
    update(current, normalized)
}

internal fun <T> booleanTuningField(
    key: String,
    update: (T, Boolean) -> T,
): TuningField<T> = TuningField(key) { current, engine, raw ->
    val parsed = when (raw) {
        "true" -> true
        "false" -> false
        else -> pipelineConfigError("tuning `$engine.$key` expects true|false, got `$raw`")
    }
    update(current, parsed)
}

internal val BNB_TUNING_SCHEMA: TuningSchema<BnbTuning> = TuningSchema(
    engine = "bnb",
    default = BnbTuning.DEFAULT,
    fields = listOf(
        intTuningField("aggressive-root-cut-rounds", min = 0) { t, v -> t.copy(aggressiveRootCutRounds = v) },
        doubleTuningField("root-cut-slice-fraction", min = 0.0, max = 1.0, minInclusive = false) { t, v ->
            t.copy(rootCutSliceFraction = v)
        },
        intTuningField("rounding-heuristic-full-depth", min = 0) { t, v -> t.copy(roundingHeuristicFullDepth = v) },
        longTuningField("rounding-heuristic-cadence", min = 1L) { t, v -> t.copy(roundingHeuristicCadence = v) },
        doubleTuningField("default-pseudocost", min = 0.0, minInclusive = false) { t, v ->
            t.copy(defaultPseudocost = v)
        },
        doubleTuningField("pseudocost-score-floor", min = 0.0, minInclusive = false) { t, v ->
            t.copy(pseudocostScoreFloor = v)
        },
        intTuningField("node-lp-compact-retired-rows", min = 1) { t, v -> t.copy(nodeLpCompactRetiredRows = v) },
        intTuningField("spatial-max-lp-bits", min = 1) { t, v -> t.copy(spatialMaxLpBits = v) },
        intTuningField("spatial-exact-cut-anchor-max-bits", min = 1) { t, v ->
            t.copy(spatialExactCutAnchorMaxBits = v)
        },
        intTuningField("spatial-exact-bound-max-bits", min = 1) { t, v -> t.copy(spatialExactBoundMaxBits = v) },
        intTuningField("spatial-exact-rounding-bits", min = 1, max = 62) { t, v ->
            t.copy(spatialExactRoundingBits = v)
        },
        intTuningField("spatial-max-propagation-steps", min = 1) { t, v -> t.copy(spatialMaxPropagationSteps = v) },
        intTuningField("spatial-max-exact-propagation-steps", min = 1) { t, v ->
            t.copy(spatialMaxExactPropagationSteps = v)
        },
        doubleTuningField("spatial-min-improvement", min = 0.0) { t, v -> t.copy(spatialMinImprovement = v) },
        doubleTuningField("spatial-min-exact-improvement", min = 0.0) { t, v ->
            t.copy(spatialMinExactImprovement = v)
        },
        intTuningField("polish-max-rounds", min = 0) { t, v -> t.copy(polishMaxRounds = v) },
        intTuningField("polish-max-iterations", min = 0) { t, v -> t.copy(polishMaxIterations = v) },
        doubleTuningField("polish-required-decrease", min = 0.0, max = 1.0, minInclusive = false) { t, v ->
            t.copy(polishRequiredDecrease = v)
        },
        doubleTuningField(
            "polish-gradient-decrease",
            min = 0.0,
            max = 1.0,
            minInclusive = false,
            maxInclusive = false,
        ) { t, v -> t.copy(polishGradientDecrease = v) },
        intTuningField("polish-initial-entries", min = 1) { t, v -> t.copy(polishInitialEntries = v) },
        intTuningField("polish-initial-rows", min = 1) { t, v -> t.copy(polishInitialRows = v) },
        intTuningField("polish-entries-per-charge", min = 1) { t, v -> t.copy(polishEntriesPerCharge = v) },
        longTuningField("max-guard-coefficient", min = 1L) { t, v -> t.copy(maxGuardCoefficient = v) },
        intTuningField("frontier-refutation-max-entries", min = 1) { t, v ->
            t.copy(frontierRefutationMaxEntries = v)
        },
        longTuningField("frontier-refutation-max-work", min = 0L) { t, v -> t.copy(frontierRefutationMaxWork = v) },
        intTuningField("frontier-refutation-max-verify-steps", min = 1) { t, v ->
            t.copy(frontierRefutationMaxVerifySteps = v)
        },
        longTuningField("frontier-refutation-max-verify-polls", min = 1L) { t, v ->
            t.copy(frontierRefutationMaxVerifyPolls = v)
        },
        intTuningField("compact-refutation-max-depth", min = 1) { t, v -> t.copy(compactRefutationMaxDepth = v) },
        intTuningField("compact-refutation-max-visited", min = 1) { t, v -> t.copy(compactRefutationMaxVisited = v) },
        longTuningField("max-retained-coverage-bytes", min = 1L) { t, v -> t.copy(maxRetainedCoverageBytes = v) },
    ),
)

// Immutable bundle of per-engine tuning structs parsed once from internal `--tune` overrides.
internal data class EngineTuning(
    val bnb: BnbTuning = BnbTuning.DEFAULT,
) {
    val isDefault: Boolean get() = this == DEFAULT

    companion object {
        val DEFAULT: EngineTuning = EngineTuning()

        internal val engines: Set<String> = setOf(BNB_TUNING_SCHEMA.engine)

        fun parse(overrides: List<String>): EngineTuning {
            if (overrides.isEmpty()) return DEFAULT
            val seen = HashSet<String>(overrides.size * 2)
            var bnb = BnbTuning.DEFAULT
            for (raw in overrides) {
                val eq = raw.indexOf('=')
                if (eq <= 0 || eq == raw.lastIndex) {
                    pipelineConfigError("malformed tuning override `$raw`; expected <engine>.<key>=<value>")
                }
                val lhs = raw.substring(0, eq)
                val value = raw.substring(eq + 1)
                if (lhs.any(Char::isWhitespace) || value.any(Char::isWhitespace)) {
                    pipelineConfigError("malformed tuning override `$raw`; whitespace is not allowed")
                }
                val dot = lhs.indexOf('.')
                if (dot <= 0 || dot == lhs.lastIndex || lhs.indexOf('.', dot + 1) >= 0) {
                    pipelineConfigError("malformed tuning key `$lhs`; expected <engine>.<key>")
                }
                val engine = lhs.substring(0, dot)
                val key = lhs.substring(dot + 1)
                if (!seen.add(lhs)) {
                    pipelineConfigError("duplicate tuning override `$lhs`")
                }
                when (engine) {
                    BNB_TUNING_SCHEMA.engine -> bnb = BNB_TUNING_SCHEMA.apply(bnb, key, value)
                    else -> pipelineConfigError(
                        "unknown tuning engine `$engine`; valid engines: ${engines.sorted().joinToString()}",
                    )
                }
            }
            return EngineTuning(bnb = bnb)
        }
    }
}
