package com.eignex.klause.solver.source

import com.eignex.klause.config.PipelineConfigException
import com.eignex.klause.config.pipelineConfigError
import com.eignex.klause.solver.source.ExecutionOptionScope.ARM_COUNTS
import com.eignex.klause.solver.source.ExecutionOptionScope.BACKTRACK
import com.eignex.klause.solver.source.ExecutionOptionScope.CALLER
import com.eignex.klause.solver.source.ExecutionOptionScope.COMPANION
import com.eignex.klause.solver.source.ExecutionOptionScope.PORTFOLIO
import com.eignex.klause.solver.source.ExecutionOptionScope.SOURCE_BOUNDARY

/** A typed execution setting. Values describe policy; workers own live heuristic state. */
class ExecutionOption<T> private constructor(
    /** Parameter key accepted by `--param <key>=<value>`. */
    val id: String,
    private val declaration: Declaration<T>,
    /** Group this parameter is listed under in help. */
    val category: ExecutionOptionCategory,
    /** Concise description of what this parameter controls. */
    val description: String,
    /** Human-readable default value shown in CLI parameter listings. */
    val defaultValue: String,
    /** Whether this development option is omitted from CLI parameter listings. */
    val hidden: Boolean = false,
    internal vararg val scopes: ExecutionOptionScope,
) {
    init {
        check(declared.put(id, this) == null) { "duplicate execution option ID `$id`" }
    }

    /** Human-readable description of accepted parameter values. */
    val valueType: String get() = declaration.description

    /** Bind this option to a value without command-line syntax. */
    operator fun invoke(value: T): ExecutionSetting<T> {
        val entry = when {
            allowance && value is Long && value < 0 ->
                OptionValue.Invalid("engine param `$id` expects a non-negative allowance")
            value is List<*> -> OptionValue.Valid(value.toList())
            else -> OptionValue.Valid(value)
        }
        return ExecutionSetting(this, entry)
    }

    /**
     * Decode [text] as a `--param` value of this option, for the settings an application reads itself. An allowance
     * accepts `unlimited` but not `auto`, which stands for no value. Throws [PipelineConfigException] for text the
     * option does not accept.
     */
    fun parse(text: String): T = declaration.parse(id, text)

    private class Declaration<V>(val description: String, val parse: (String, String) -> V) {
        operator fun invoke(
            id: String, category: ExecutionOptionCategory, description: String, default: String,
            vararg scopes: ExecutionOptionScope,
            hidden: Boolean = false,
        ): ExecutionOption<V> = ExecutionOption(id, this, category, description, default, hidden, *scopes)
    }

    internal val allowance: Boolean get() = declaration === Companion.allowance

    /** Tuning and resource settings, separate from source declarations. */
    companion object {
        // Every option registers here as it is constructed, so this initializes before the first declaration.
        private val declared = linkedMapOf<String, ExecutionOption<*>>()

        private val CAT_GENERAL = ExecutionOptionCategory.GENERAL
        private val CAT_PORTFOLIO = ExecutionOptionCategory.PORTFOLIO
        private val CAT_BACKTRACK = ExecutionOptionCategory.BACKTRACK
        private val CAT_LP = ExecutionOptionCategory.LP
        private val CAT_LOCAL_SEARCH = ExecutionOptionCategory.LOCAL_SEARCH
        private val CAT_ARITHMETIC = ExecutionOptionCategory.ARITHMETIC

        private fun expected(key: String, value: String, type: String): Nothing =
            pipelineConfigError("engine param `$key` expects $type, got `$value`")

        private val bool = Declaration("true|false") { key, raw ->
            when (raw.lowercase()) {
                "true", "1", "on", "yes" -> true
                "false", "0", "off", "no" -> false
                else -> expected(key, raw, "a boolean")
            }
        }
        private val int = Declaration("integer") { key, raw -> raw.toIntOrNull() ?: expected(key, raw, "an integer") }
        private val long = Declaration("integer") { key, raw -> raw.toLongOrNull() ?: expected(key, raw, "an integer") }
        private val string = Declaration("string") { _, raw -> raw }
        private val labels = Declaration("label,...") { _, raw ->
            raw.split(",").map { it.trim() }.filter { it.isNotEmpty() }
        }
        private val allowance = Declaration("auto|unlimited|<integer>") { key, raw ->
            if (raw.lowercase() == "unlimited") null else raw.toLongOrNull()?.takeIf { it >= 0 }
                ?: expected(key, raw, "auto, unlimited or a non-negative integer")
        }

        /** Stop after supported source or finite preparation without constructing search workers. */
        val dryRunPresolve: ExecutionOption<Boolean> = bool(
            "dry-run-presolve", CAT_GENERAL,
            "Stop after preparation and print a presolve summary without solving.", "false",
            SOURCE_BOUNDARY,
            hidden = true,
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
        )

        /** Cumulative source LP work, including preparation, numerical advances and certificates. */
        val sourceLpWorkLimit: ExecutionOption<Long?> = allowance(
            "source-lp-work-limit", CAT_LP,
            "Cumulative source LP work limit (preparation, advances, and certificates).", "unlimited",
            COMPANION,
        )

        /** Cumulative source preparation, proof replay and modeled retained coverage allocation in bytes. */
        val sourceLpAllocationLimit: ExecutionOption<Long?> = allowance(
            "source-lp-allocation-limit", CAT_LP,
            "Cumulative modeled byte limit for source LP preparation and replay.", "unlimited",
            COMPANION,
        )

        /** Native polynomial or function arithmetic work; null means unlimited. */
        val nraWorkLimit: ExecutionOption<Long?> = allowance(
            "nra-work-limit", CAT_ARITHMETIC,
            "Polynomial and transcendental real arithmetic work allowance.", "unlimited",
        )

        /** Dense polynomial coefficient capacity; null means unlimited. */
        val nraDenseCoefficients: ExecutionOption<Long?> = allowance(
            "nra-dense-coefficients", CAT_ARITHMETIC, "Dense polynomial coefficient representation cap.", "unlimited",
        )

        /** Polynomial matrix capacity; null means unlimited. */
        val nraMatrixCells: ExecutionOption<Long?> = allowance(
            "nra-matrix-cells", CAT_ARITHMETIC, "Polynomial matrix cell capacity cap.", "auto",
        )

        /** Nonlinear integer candidate attempts; null means unlimited. */
        val niaCandidates: ExecutionOption<Long?> = allowance(
            "nia-candidates", CAT_ARITHMETIC, "Nonlinear integer candidate completion attempt cap.", "unlimited",
        )

        /** Nonlinear integer heuristic moves; null means unlimited. */
        val niaMoves: ExecutionOption<Long?> = allowance(
            "nia-moves", CAT_ARITHMETIC, "Nonlinear integer neighborhood heuristic move cap.", "unlimited",
        )

        /** Native heuristic proposal cap. */
        val maxFlips: ExecutionOption<Long> = long(
            "max-flips", CAT_LOCAL_SEARCH, "Maximum local-search flip/move proposals per worker.", "unlimited",
            COMPANION,
        )

        /** Native heuristic and finite traversal instruction cap. */
        val maxInstructions: ExecutionOption<Long> = long(
            "max-instructions", CAT_LOCAL_SEARCH,
            "Maximum local-search evaluation instructions per worker.", "unlimited",
            COMPANION,
        )

        /** ALNS destroy and repair iteration cap. */
        val alnsIterations: ExecutionOption<Int> = int(
            "alns-iterations", CAT_LOCAL_SEARCH, "Maximum ALNS destroy-and-repair iterations.", "unlimited",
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
            BACKTRACK,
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
        )

        /** The `arm` execution setting. */
        val localSearchArm: ExecutionOption<String> = string(
            "arm", CAT_PORTFOLIO, "Pin one curated local-search arm by catalog label (e.g. cbls/fixed).", "auto",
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
            PORTFOLIO,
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
        val backtrackArmsByLabel: ExecutionOption<List<String>> = labels(
            "bt-arm", CAT_PORTFOLIO,
            "Pin named backtrack arms by catalog label (comma-separated).", "auto",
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
         * Hidden outer safety work limit for routing and presolve; `auto` uses the emphasis-scaled O(1)
         * safety limit, `unlimited` removes the outer safety ceiling, and an explicit value overrides only
         * the outer ceiling while per-pass effort caps stay in effect. The application that calls the library
         * owns this key and passes the allowance on as a budget: every library route refuses it as unknown.
         */
        val presolveWorkLimit: ExecutionOption<Long?> = allowance(
            "presolve-work-limit", CAT_GENERAL, "Optional outer presolve work safety limit.", "auto",
            CALLER,
            hidden = true,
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
    internal val tuning: EngineTuning = EngineTuning.DEFAULT,
    private val tuningOverrides: List<String> = emptyList(),
) {
    /** Capture typed settings. Library callers need no frontend strings or consumption ordering. */
    constructor(vararg settings: ExecutionSetting<*>) : this(captureSettings(settings), null)

    /**
     * Layer internal engine tuning overrides (`<engine>.<key>=<value>`). Strictly validated once when attached
     * and kept separate from the public [ExecutionOption] surface.
     */
    fun withTuning(overrides: List<String>): ExecutionOptions {
        if (overrides.isEmpty()) return this
        val combined = tuningOverrides + overrides
        val parsed = EngineTuning.parse(combined)
        return ExecutionOptions(values, malformed, parsed, combined)
    }

    /** Whether an arm count or engine-mix count was supplied explicitly. */
    val explicitArms: Boolean
        get() = values.keys.any { ExecutionOption.byId[it]?.scopes?.contains(ARM_COUNTS) == true }

    // Policy checks inspect an override without consuming it from a plan.
    internal operator fun <T> get(option: ExecutionOption<T>): T? = checked()[option.id].read(null)

    internal fun reader(): ExecutionOptionReader = ExecutionOptionReader(checked())

    private fun checked(): Map<String, OptionValue> {
        malformed?.let { pipelineConfigError(it) }
        return values
    }

    internal fun validateKnown() {
        for (entry in checked().values) if (entry is OptionValue.Invalid) entry.reject()
        val unknown = values.keys - ExecutionOption.byId.keys
        if (unknown.isNotEmpty()) rejectUnused("source", unknown, ExecutionOption.byId.keys.joinToString())
    }

    internal fun forFinite(seed: Long, companionLimits: Boolean): ExecutionOptions {
        val finite = mutableMapOf<String, OptionValue>()
        for ((key, value) in values) {
            val scopes = ExecutionOption.byId[key]?.scopes.orEmpty()
            if (SOURCE_BOUNDARY !in scopes && !(companionLimits && COMPANION in scopes)) finite[key] = value
        }
        finite[ExecutionOption.seed.id] = OptionValue.Valid(seed)
        return ExecutionOptions(finite, malformed, tuning, tuningOverrides)
    }

    internal fun withSetting(setting: ExecutionSetting<*>): ExecutionOptions =
        ExecutionOptions(values + (setting.option.id to setting.value), malformed, tuning, tuningOverrides)

    /** Frontend syntax capture for immutable execution settings. */
    companion object {
        /**
         * Capture repeatable frontend `key=value` parameters once. Invalid values retain their
         * diagnostic until the selected route consumes them, preserving dry-run and annotation rules.
         */
        fun parse(pairs: List<String>): ExecutionOptions {
            val raw = linkedMapOf<String, String>()
            val conflicting = mutableSetOf<String>()
            for (pair in pairs) {
                val eq = pair.indexOf('=')
                if (eq <= 0) {
                    return ExecutionOptions(
                        emptyMap(),
                        "malformed engine param `$pair`; expected key=value",
                    )
                }
                val key = pair.take(eq)
                val value = pair.substring(eq + 1)
                val previous = raw.put(key, value)
                if (previous != null && ExecutionOption.byId[key]?.allowance == true &&
                    previous.lowercase() != value.lowercase() &&
                    (previous.toLongOrNull() == null || previous.toLongOrNull() != value.toLongOrNull())
                ) {
                    conflicting += key
                }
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
                        OptionValue.Valid(option.parse(value))
                    } catch (failure: PipelineConfigException) {
                        OptionValue.Invalid(requireNotNull(failure.message))
                    }
                }
            }
            return ExecutionOptions(values, null)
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

// A captured null means unlimited. Only an absent or automatic option uses the route default.
@Suppress("UNCHECKED_CAST")
private fun <T> OptionValue?.read(default: T): T = when (this) {
    null, OptionValue.Automatic -> default
    is OptionValue.Valid -> value as T
    is OptionValue.Invalid -> reject()
}

// Each plan consumes its own copy. A dry run may finish before unrelated settings are examined.
internal class ExecutionOptionReader(values: Map<String, OptionValue>) {
    private val remaining = values.toMutableMap()

    operator fun <T> get(option: ExecutionOption<T>): T? = remaining.remove(option.id).read(null)

    fun <T> defaulted(option: ExecutionOption<T>, default: T): T = remaining.remove(option.id).read(default)

    fun finish(engine: String, valid: String) {
        if (remaining.isNotEmpty()) rejectUnused(engine, remaining.keys, valid)
    }
}

private fun rejectUnused(engine: String, keys: Set<String>, valid: String): Nothing =
    pipelineConfigError("unknown $engine engine param(s) ${keys.joinToString()}; valid keys: $valid")
