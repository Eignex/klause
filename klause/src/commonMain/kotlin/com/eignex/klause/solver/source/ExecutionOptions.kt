package com.eignex.klause.solver.source

import com.eignex.klause.config.PipelineConfigException
import com.eignex.klause.config.pipelineConfigError
import com.eignex.klause.solver.source.ExecutionOptionScope.ARM_COUNTS
import com.eignex.klause.solver.source.ExecutionOptionScope.BACKTRACK
import com.eignex.klause.solver.source.ExecutionOptionScope.BACKTRACK_POOL
import com.eignex.klause.solver.source.ExecutionOptionScope.CALLER
import com.eignex.klause.solver.source.ExecutionOptionScope.COMPANION_STRATEGY
import com.eignex.klause.solver.source.ExecutionOptionScope.LOCAL_SEARCH
import com.eignex.klause.solver.source.ExecutionOptionScope.NONLINEAR_INTEGER
import com.eignex.klause.solver.source.ExecutionOptionScope.OPEN_LINEAR
import com.eignex.klause.solver.source.ExecutionOptionScope.OPEN_STRATEGY
import com.eignex.klause.solver.source.ExecutionOptionScope.POLYNOMIAL
import com.eignex.klause.solver.source.ExecutionOptionScope.PORTFOLIO
import com.eignex.klause.solver.source.ExecutionOptionScope.SOURCE_BOUNDARY
import com.eignex.klause.solver.source.ExecutionOptionScope.SOURCE_LP

/** A typed execution setting. Values describe policy; workers own live heuristic state. */
class ExecutionOption<T> private constructor(
    /** Parameter key accepted by `--param <key>=<value>`. */
    val id: String,
    private val kind: ValueKind,
    /** Group this parameter is listed under in help. */
    val category: ExecutionOptionCategory,
    /** Concise description of what this parameter controls. */
    val description: String,
    /** Human-readable default value shown in CLI parameter listings. */
    val defaultValue: String,
    scope: ExecutionOptionScope,
    vararg more: ExecutionOptionScope,
) {
    internal val scopes: Set<ExecutionOptionScope> = setOf(scope, *more)

    init {
        check(declared.put(id, this) == null) { "duplicate execution option ID `$id`" }
    }

    /** Human-readable description of accepted parameter values. */
    val valueType: String get() = kind.description

    /** Bind this option to a value without command-line syntax. */
    @Suppress("UNCHECKED_CAST")
    operator fun invoke(value: T): ExecutionSetting<T> {
        val captured = if (value is List<*>) value.toList() else value
        val entry = try {
            if (kind == ValueKind.ALLOWANCE && captured != null && (captured as Long) < 0) {
                pipelineConfigError("engine param `$id` expects a non-negative allowance")
            }
            OptionValue.Valid(captured)
        } catch (failure: PipelineConfigException) {
            OptionValue.Invalid(requireNotNull(failure.message))
        }
        return ExecutionSetting(this, entry)
    }

    /**
     * Decode [text] as a `--param` value of this option, for the settings an application reads itself. An allowance
     * accepts `unlimited` but not `auto`, which stands for no value. Throws [PipelineConfigException] for text the
     * option does not accept.
     */
    fun parse(text: String): T = decode(EngineParams(id, text))

    @Suppress("UNCHECKED_CAST")
    internal fun decode(params: EngineParams): T = when (kind) {
        ValueKind.LONG -> params.long()

        ValueKind.INT -> params.int()

        ValueKind.BOOLEAN -> params.bool()

        ValueKind.STRING -> params.value

        ValueKind.LABELS -> params.value.split(",").map { it.trim() }.filter { it.isNotEmpty() }

        ValueKind.ALLOWANCE -> params.value.let { raw ->
            when (raw.lowercase()) {
                "unlimited" -> null

                else -> raw.toLongOrNull()?.takeIf { it >= 0 }
                    ?: pipelineConfigError(
                        "engine param `$id` expects auto, unlimited or a non-negative integer, got `$raw`",
                    )
            }
        }
    } as T

    private enum class ValueKind(val description: String) {
        LONG("integer"),
        INT("integer"),
        BOOLEAN("true|false"),
        STRING("string"),
        LABELS("label,..."),
        ALLOWANCE("auto|unlimited|<integer>"),
    }

    private class Declaration<V>(private val kind: ValueKind) {
        operator fun invoke(
            id: String, category: ExecutionOptionCategory, description: String, default: String,
            scope: ExecutionOptionScope, vararg more: ExecutionOptionScope,
        ): ExecutionOption<V> = ExecutionOption(id, kind, category, description, default, scope, *more)
    }

    internal val allowance: Boolean get() = kind == ValueKind.ALLOWANCE

    /** Tuning and resource settings, separate from source declarations. */
    companion object {
        // Every option registers here as it is constructed, so this initializes before the first declaration.
        private val declared = linkedMapOf<String, ExecutionOption<*>>()

        private val CAT_GENERAL = ExecutionOptionCategory.GENERAL
        private val CAT_PRESOLVE = ExecutionOptionCategory.PRESOLVE
        private val CAT_PORTFOLIO = ExecutionOptionCategory.PORTFOLIO
        private val CAT_BACKTRACK = ExecutionOptionCategory.BACKTRACK
        private val CAT_LP = ExecutionOptionCategory.LP
        private val CAT_LOCAL_SEARCH = ExecutionOptionCategory.LOCAL_SEARCH
        private val CAT_ARITHMETIC = ExecutionOptionCategory.ARITHMETIC

        private val bool = Declaration<Boolean>(ValueKind.BOOLEAN)
        private val int = Declaration<Int>(ValueKind.INT)
        private val long = Declaration<Long>(ValueKind.LONG)
        private val string = Declaration<String>(ValueKind.STRING)
        private val allowance = Declaration<Long?>(ValueKind.ALLOWANCE)

        /** Stop after supported source or finite preparation without constructing search workers. */
        val dryRunPresolve: ExecutionOption<Boolean> = bool(
            "dry-run-presolve", CAT_GENERAL,
            "Stop after preparation and print a presolve summary without solving.", "false",
            SOURCE_BOUNDARY,
        )

        /** Shared decision and heuristic instruction allowance; null means unlimited. */
        val nodeLimit: ExecutionOption<Long?> = allowance(
            "node-limit", CAT_GENERAL, "Shared decision and heuristic instruction allowance.", "unlimited",
            SOURCE_BOUNDARY,
        )

        /** Native open arithmetic work, independent of the shared node allowance. */
        val openWorkLimit: ExecutionOption<Long?> = allowance(
            "open-work-limit", CAT_ARITHMETIC,
            "Open linear arithmetic work limit, separate from node-limit.", "unlimited",
            OPEN_LINEAR,
        )

        /** Cumulative source LP work, including preparation, numerical advances and certificates. */
        val sourceLpWorkLimit: ExecutionOption<Long?> = allowance(
            "source-lp-work-limit", CAT_LP,
            "Cumulative source LP work limit (preparation, advances, and certificates).", "unlimited",
            SOURCE_LP,
        )

        /** Cumulative source preparation, proof replay and modeled retained coverage allocation in bytes. */
        val sourceLpAllocationLimit: ExecutionOption<Long?> = allowance(
            "source-lp-allocation-limit", CAT_LP,
            "Cumulative modeled byte limit for source LP preparation and replay.", "unlimited",
            SOURCE_LP,
        )

        /** Native polynomial or function arithmetic work; null means unlimited. */
        val nraWorkLimit: ExecutionOption<Long?> = allowance(
            "nra-work-limit", CAT_ARITHMETIC,
            "Polynomial and transcendental real arithmetic work allowance.", "unlimited",
            POLYNOMIAL,
        )

        /** Dense polynomial coefficient capacity; null means unlimited. */
        val nraDenseCoefficients: ExecutionOption<Long?> = allowance(
            "nra-dense-coefficients", CAT_ARITHMETIC, "Dense polynomial coefficient representation cap.", "unlimited",
            POLYNOMIAL,
        )

        /** Polynomial matrix capacity; null means unlimited. */
        val nraMatrixCells: ExecutionOption<Long?> = allowance(
            "nra-matrix-cells", CAT_ARITHMETIC, "Polynomial matrix cell capacity cap.", "auto",
            POLYNOMIAL,
        )

        /** Nonlinear integer candidate attempts; null means unlimited. */
        val niaCandidates: ExecutionOption<Long?> = allowance(
            "nia-candidates", CAT_ARITHMETIC, "Nonlinear integer candidate completion attempt cap.", "unlimited",
            NONLINEAR_INTEGER,
        )

        /** Nonlinear integer heuristic moves; null means unlimited. */
        val niaMoves: ExecutionOption<Long?> = allowance(
            "nia-moves", CAT_ARITHMETIC, "Nonlinear integer neighborhood heuristic move cap.", "unlimited",
            NONLINEAR_INTEGER,
        )

        /** Native heuristic proposal cap. */
        val maxFlips: ExecutionOption<Long> = long(
            "max-flips", CAT_LOCAL_SEARCH, "Maximum local-search flip/move proposals per worker.", "unlimited",
            COMPANION_STRATEGY, OPEN_STRATEGY,
        )

        /** Native heuristic and finite traversal instruction cap. */
        val maxInstructions: ExecutionOption<Long> = long(
            "max-instructions", CAT_LOCAL_SEARCH,
            "Maximum local-search evaluation instructions per worker.", "unlimited",
            COMPANION_STRATEGY, OPEN_STRATEGY,
        )

        /** ALNS destroy and repair iteration cap. */
        val alnsIterations: ExecutionOption<Int> = int(
            "alns-iterations", CAT_LOCAL_SEARCH, "Maximum ALNS destroy-and-repair iterations.", "unlimited",
            OPEN_STRATEGY,
        )

        /** Whether an exact source runs the search it brings itself as a portfolio arm. */
        val sourceArm: ExecutionOption<Boolean> = bool(
            "source-arm", CAT_ARITHMETIC,
            "Run an SMT-LIB script in an incremental session beside the engines that decide its lowered form. " +
                "Other sources accept it without effect.", "true",
            SOURCE_BOUNDARY,
        )

        /** The `max-decisions` execution setting. */
        val maxDecisions: ExecutionOption<Long> = long(
            "max-decisions", CAT_BACKTRACK, "Maximum branching decisions per backtrack worker.", "unlimited",
            OPEN_STRATEGY, BACKTRACK,
        )

        /** The `pb-learning` execution setting. */
        val pbLearning: ExecutionOption<Boolean> = bool(
            "pb-learning", CAT_BACKTRACK, "Enable pseudo-Boolean cutting-planes conflict learning.", "auto",
            BACKTRACK,
        )

        /** The `integer-row-learning` execution setting. */
        val integerRowLearning: ExecutionOption<Boolean> = bool(
            "integer-row-learning", CAT_BACKTRACK, "Enable integer linear-row conflict learning.", "auto",
            BACKTRACK,
        )

        /** The `seed` execution setting. */
        val seed: ExecutionOption<Long> = long(
            "seed", CAT_GENERAL, "Random seed override for solver workers (see also -r).", "0",
            PORTFOLIO,
        )

        /** The `dry-run-solver` execution setting. */
        val dryRunSolver: ExecutionOption<Boolean> = bool(
            "dry-run-solver", CAT_GENERAL,
            "Print the resolved solver / arm configuration to stderr without solving.", "false",
            LOCAL_SEARCH,
        )

        /** The `arm` execution setting. */
        val localSearchArm: ExecutionOption<String> = string(
            "arm", CAT_PORTFOLIO, "Pin one curated local-search arm by catalog label (e.g. cbls/fixed).", "auto",
            LOCAL_SEARCH,
        )

        /** The `arms` execution setting. */
        val arms: ExecutionOption<Int> = int(
            "arms", CAT_PORTFOLIO,
            "Total portfolio arm pool size (overrides auto-tuning from -p).", "max(6, cores + 2)",
            PORTFOLIO, ARM_COUNTS,
        )

        /** The `ls` execution setting. */
        val localSearchArms: ExecutionOption<Int> = int(
            "ls", CAT_PORTFOLIO, "Number of local-search arms in a mixed portfolio.", "auto",
            PORTFOLIO, ARM_COUNTS,
        )

        /** The `bt` execution setting. */
        val backtrackArms: ExecutionOption<Int> = int(
            "bt", CAT_PORTFOLIO, "Number of backtrack arms in a mixed portfolio.", "auto",
            PORTFOLIO, ARM_COUNTS,
        )

        /** Opt-in single-lane portfolio diagnostic work allowance. */
        val portfolioWork: ExecutionOption<Long> = long(
            "portfolio-work", CAT_PORTFOLIO, "Single-lane portfolio diagnostic work allowance.", "none",
            PORTFOLIO,
        )

        /** Drive every scheduling and admission decision from charged work instead of elapsed time. */
        val reproducible: ExecutionOption<Boolean> = bool(
            "reproducible", CAT_GENERAL,
            "Schedule presolve, portfolio slices, and companions from work instead of time.", "false",
            PORTFOLIO,
        )

        /** Stream physical phase and lifecycle progress independently of deterministic work diagnostics. */
        val portfolioProgress: ExecutionOption<Boolean> = bool(
            "portfolio-progress", CAT_PORTFOLIO,
            "Emit phase and lifecycle progress of a finite portfolio. Open sources accept it without effect.", "false",
            OPEN_STRATEGY, PORTFOLIO,
        )

        /** The `ls-residuals` execution setting. */
        val lsResiduals: ExecutionOption<Boolean> = bool(
            "ls-residuals", CAT_LOCAL_SEARCH,
            "Include constraint residual diagnostics in local-search statistics.", "false",
            PORTFOLIO,
        )

        /** The `ls-phase-times` execution setting. */
        val lsPhaseTimes: ExecutionOption<Boolean> = bool(
            "ls-phase-times", CAT_LOCAL_SEARCH,
            "Include per-phase timing breakdowns in local-search statistics.", "false",
            PORTFOLIO,
        )

        /** The `bt-arm` execution setting. */
        val backtrackArmsByLabel: ExecutionOption<List<String>> = ExecutionOption(
            "bt-arm", ValueKind.LABELS, CAT_PORTFOLIO,
            "Pin named backtrack arms by catalog label (comma-separated).", "auto",
            BACKTRACK_POOL,
        )

        /**
         * Whether a solve may prove bounds of open integers while it selects a route. The application that calls the
         * library owns this key: `klause` reads it, and every library route refuses it as unknown.
         */
        val openBoundProof: ExecutionOption<Boolean> = bool(
            "open-bound-proof", CAT_GENERAL,
            "Include open-model bound-proof routing when proving optimality.", "true",
            CALLER,
        )

        /**
         * Work shared by routing and source preparation; null means unlimited. The application that calls the library
         * owns this key and passes the allowance on as a budget: every library route refuses it as unknown.
         */
        val presolveWorkLimit: ExecutionOption<Long?> = allowance(
            "presolve-work-limit", CAT_PRESOLVE, "Shared presolve work allowance.", "auto",
            CALLER,
        )

        /** All registered execution options in declaration order, with those only the calling application reads. */
        val entries: List<ExecutionOption<*>> get() = declared.values.toList()

        // The options a library route accepts. The caller's are left out, so a route that is given one refuses it like
        // an unregistered key instead of ignoring it.
        internal val byId: Map<String, ExecutionOption<*>> = declared.filterValues { CALLER !in it.scopes }
    }
}

/** One immutable typed execution setting, created by invoking an [ExecutionOption]. */
class ExecutionSetting<T> internal constructor(
    internal val option: ExecutionOption<T>,
    internal val value: OptionValue,
)

/**
 * Immutable execution configuration. Repeated tuning settings use the last value; repeated allowances must
 * agree. The same options can resolve independent plans.
 */
class ExecutionOptions private constructor(
    private val values: Map<String, OptionValue>,
    private val malformed: String?,
    internal val originalPairs: List<String>,
    internal val tuning: EngineTuning = EngineTuning.DEFAULT,
    internal val tuningOverrides: List<String> = emptyList(),
) {
    /** Capture typed settings. Library callers need no frontend strings or consumption ordering. */
    constructor(vararg settings: ExecutionSetting<*>) : this(
        captureSettings(settings),
        null,
        emptyList(),
    )

    /**
     * Layer internal engine tuning overrides (`<engine>.<key>=<value>`). Strictly validated once when attached
     * and kept separate from the public [ExecutionOption] surface.
     */
    fun withTuning(overrides: List<String>): ExecutionOptions {
        if (overrides.isEmpty()) return this
        val combined = tuningOverrides + overrides
        val parsed = EngineTuning.parse(combined)
        return ExecutionOptions(values, malformed, originalPairs, parsed, combined)
    }

    /** Whether an arm count or engine-mix count was supplied explicitly. */
    val explicitArms: Boolean get() = ExecutionOptionScope.ARM_COUNTS.keys.any { it in values }

    internal val bound = BoundExecutionOptions(values, malformed)

    internal fun reader(): ExecutionOptionReader = bound.plan()

    internal fun without(vararg options: ExecutionOption<*>): ExecutionOptions =
        excluding(options.mapTo(mutableSetOf()) { it.id })

    internal fun without(scope: ExecutionOptionScope): ExecutionOptions = excluding(scope.keys)

    internal fun without(scopes: Set<ExecutionOptionScope>): ExecutionOptions =
        excluding(scopes.flatMapTo(mutableSetOf()) { it.keys })

    private fun excluding(keys: Set<String>): ExecutionOptions {
        if (malformed == null && values.keys.none { it in keys }) return this
        return ExecutionOptions(
            values - keys,
            malformed,
            originalPairs.filter { it.substringBefore('=') !in keys },
            tuning,
            tuningOverrides,
        )
    }

    internal fun overriddenBy(other: ExecutionOptions): ExecutionOptions {
        val mergedOverrides = when {
            other.tuningOverrides.isEmpty() -> tuningOverrides
            tuningOverrides.isEmpty() -> other.tuningOverrides
            else -> tuningOverrides + other.tuningOverrides
        }
        val mergedTuning = when {
            other.tuningOverrides.isEmpty() -> tuning
            tuningOverrides.isEmpty() -> other.tuning
            else -> EngineTuning.parse(mergedOverrides)
        }
        return ExecutionOptions(
            values + other.values,
            other.malformed ?: malformed,
            originalPairs + other.originalPairs,
            mergedTuning,
            mergedOverrides,
        )
    }

    /** Frontend syntax capture for immutable execution settings. */
    companion object {
        /**
         * Capture repeatable frontend `key=value` parameters once. Invalid values retain their
         * diagnostic until the selected route consumes them, preserving dry-run and annotation rules.
         */
        fun parse(pairs: List<String>): ExecutionOptions {
            val captured = pairs.toList()
            val raw = linkedMapOf<String, String>()
            val conflicting = mutableSetOf<String>()
            for (pair in captured) {
                val eq = pair.indexOf('=')
                if (eq <= 0) {
                    return ExecutionOptions(
                        emptyMap(),
                        "malformed engine param `$pair`; expected key=value",
                        captured,
                    )
                }
                val key = pair.take(eq)
                val value = pair.substring(eq + 1)
                if (ExecutionOption.byId[key]?.allowance == true && raw[key]?.lowercase()?.let {
                        it != value.lowercase() &&
                            (it.toLongOrNull() == null || it.toLongOrNull() != value.toLongOrNull())
                    } == true
                ) {
                    conflicting += key
                }
                raw[key] = value
            }
            val values = raw.mapValues { (key, value) ->
                val option = ExecutionOption.byId[key]
                if (key in conflicting) {
                    OptionValue.Invalid("conflicting engine param `$key`")
                } else if (option?.allowance == true && value.lowercase() == "auto") {
                    OptionValue.Automatic
                } else if (option == null) {
                    OptionValue.Valid(Unit)
                } else {
                    try {
                        OptionValue.Valid(option.decode(EngineParams(key, value)))
                    } catch (failure: PipelineConfigException) {
                        OptionValue.Invalid(requireNotNull(failure.message))
                    }
                }
            }
            return ExecutionOptions(values, null, captured)
        }

        private fun captureSettings(settings: Array<out ExecutionSetting<*>>): Map<String, OptionValue> {
            val values = linkedMapOf<String, OptionValue>()
            for (setting in settings) {
                val previous = values[setting.option.id]
                val value = setting.value
                values[setting.option.id] = if (setting.option.allowance && previous != null &&
                    (previous !is OptionValue.Valid || value !is OptionValue.Valid || previous.value != value.value)
                ) {
                    OptionValue.Invalid("conflicting engine param `${setting.option.id}`")
                } else {
                    value
                }
            }
            return values
        }
    }
}

internal sealed class OptionValue {
    data object Automatic : OptionValue()
    class Valid(val value: Any?) : OptionValue()
    class Invalid(val message: String) : OptionValue() {
        fun reject(): Nothing = pipelineConfigError(message)
    }
}

internal interface ExecutionOptionValues {
    operator fun <T> get(option: ExecutionOption<T>): T?
    fun <T> defaulted(option: ExecutionOption<T>, default: T): T = get(option) ?: default
}

internal abstract class ExecutionOptionReader : ExecutionOptionValues {
    abstract fun finish(engine: String, valid: String)
}

// The values are decoded at capture. Policies can inspect explicit overrides without consuming a recipe's keys.
internal class BoundExecutionOptions(
    private val values: Map<String, OptionValue>,
    private val malformed: String?,
) : ExecutionOptionValues {
    @Suppress("UNCHECKED_CAST")
    override operator fun <T> get(option: ExecutionOption<T>): T? {
        malformed?.let { pipelineConfigError(it) }
        return when (val entry = values[option.id]) {
            null, OptionValue.Automatic -> null

            is OptionValue.Valid -> entry.value as T?

            is OptionValue.Invalid -> entry.reject()
        }
    }

    @Suppress("UNCHECKED_CAST")
    override fun <T> defaulted(option: ExecutionOption<T>, default: T): T =
        if (values[option.id] is OptionValue.Valid) get(option) as T else get(option) ?: default

    fun validateKnown() {
        malformed?.let { pipelineConfigError(it) }
        for (entry in values.values) if (entry is OptionValue.Invalid) entry.reject()
        val unknown = values.keys - ExecutionOption.byId.keys
        if (unknown.isNotEmpty()) rejectUnused("source", unknown, ExecutionOption.byId.keys.joinToString())
    }

    // Only a plan needs a consumption ledger. A dry run may finish before unrelated settings are examined.
    fun plan(): ExecutionOptionReader {
        malformed?.let { pipelineConfigError(it) }
        return object : ExecutionOptionReader() {
            private val remaining = values.keys.toMutableSet()

            override fun <T> get(option: ExecutionOption<T>): T? =
                if (remaining.remove(option.id)) this@BoundExecutionOptions[option] else null

            override fun <T> defaulted(option: ExecutionOption<T>, default: T): T =
                if (remaining.remove(option.id)) this@BoundExecutionOptions.defaulted(option, default) else default

            override fun finish(engine: String, valid: String) {
                if (remaining.isNotEmpty()) rejectUnused(engine, remaining, valid)
            }
        }
    }

    private fun rejectUnused(engine: String, keys: Set<String>, valid: String): Nothing =
        pipelineConfigError("unknown $engine engine param(s) ${keys.joinToString()}; valid keys: $valid")
}
