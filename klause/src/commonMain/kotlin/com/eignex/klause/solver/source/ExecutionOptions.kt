package com.eignex.klause.solver.source

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.config.PipelineConfigException
import com.eignex.klause.config.pipelineConfigError
import com.eignex.klause.localsearch.strategy.AxisEdits
import com.eignex.klause.localsearch.strategy.AxisToken
import com.eignex.klause.meta.coreguided.CoreRefinementMode
import com.eignex.klause.presolve.AffinePivotOrder
import com.eignex.klause.solver.open.OpenBranching
import com.eignex.klause.solver.source.ExecutionOptionScope.ARM_COUNTS
import com.eignex.klause.solver.source.ExecutionOptionScope.BACKTRACK_POOL
import com.eignex.klause.solver.source.ExecutionOptionScope.BACKTRACK_SELECTORS
import com.eignex.klause.solver.source.ExecutionOptionScope.COMPANION_STRATEGY
import com.eignex.klause.solver.source.ExecutionOptionScope.LOCAL_SEARCH
import com.eignex.klause.solver.source.ExecutionOptionScope.NONLINEAR_INTEGER
import com.eignex.klause.solver.source.ExecutionOptionScope.OPEN_LINEAR
import com.eignex.klause.solver.source.ExecutionOptionScope.OPEN_STRATEGY
import com.eignex.klause.solver.source.ExecutionOptionScope.POLYNOMIAL
import com.eignex.klause.solver.source.ExecutionOptionScope.PORTFOLIO
import com.eignex.klause.solver.source.ExecutionOptionScope.PORTFOLIO_PROOF
import com.eignex.klause.solver.source.ExecutionOptionScope.PRESOLVE
import com.eignex.klause.solver.source.ExecutionOptionScope.SOURCE_BOUNDARY
import com.eignex.klause.solver.source.ExecutionOptionScope.SOURCE_CUTS
import com.eignex.klause.solver.source.ExecutionOptionScope.SOURCE_LP

/** A typed execution setting. Values describe policy; workers own live heuristic state. */
class ExecutionOption<T> private constructor(
    /** Parameter key accepted by `--param <key>=<value>`. */
    val id: String,
    private val kind: ValueKind,
    /** Logical group for CLI help and discovery (e.g. `general`, `presolve`, `backtrack`, `lp`). */
    val category: String,
    /** Concise description of what this parameter controls. */
    val description: String,
    /** Human-readable default value shown in CLI parameter listings. */
    val defaultValue: String,
    use: ExecutionOptionUse<T>,
    vararg more: ExecutionOptionUse<T>,
) {
    private val uses: List<ExecutionOptionUse<T>> = listOf(use, *more)
    internal val scopes: Set<ExecutionOptionScope> = uses.mapTo(linkedSetOf()) { it.scope }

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
            if (kind == ValueKind.SCALAR_AXIS) scalarTokens(captured as List<AxisToken>, id)
            if (kind == ValueKind.POSITIVE_LONG) positiveLong(captured as Long)
            if (kind == ValueKind.ALLOWANCE && captured != null && (captured as Long) < 0) {
                pipelineConfigError("engine param `$id` expects a non-negative allowance")
            }
            OptionValue.Valid(captured)
        } catch (failure: PipelineConfigException) {
            OptionValue.Invalid(requireNotNull(failure.message), configuration = true)
        }
        return ExecutionSetting(this, entry)
    }

    @Suppress("UNCHECKED_CAST")
    internal fun decode(params: EngineParams): T = when (kind) {
        ValueKind.LONG -> params.long()

        ValueKind.POSITIVE_LONG -> positiveLong(params.long())

        ValueKind.INT -> params.int()

        ValueKind.DOUBLE -> params.double()

        ValueKind.BOOLEAN -> params.bool()

        ValueKind.STRING -> params.value

        ValueKind.AFFINE_PIVOT_ORDER -> params.value.let { raw ->
            AffinePivotOrder.entries.firstOrNull { it.name.equals(raw, ignoreCase = true) }
                ?: pipelineConfigError(
                    "engine param `$id` expects " +
                        AffinePivotOrder.entries.joinToString("|") { it.name.lowercase() } + ", got `$raw`",
                )
        }

        ValueKind.CORE_REFINEMENT -> params.value.let { raw ->
            CoreRefinementMode.entries.firstOrNull { it.name.equals(raw, ignoreCase = true) }
                ?: pipelineConfigError("engine param `$id` expects none|deletion|reasons, got `$raw`")
        }

        ValueKind.VARIABLE_SELECTOR -> params.varSelectorKind()

        ValueKind.VALUE_SELECTOR -> params.valSelectorKind()

        ValueKind.SOURCES -> AxisEdits.tokens(params.value)

        ValueKind.SCALAR_AXIS -> scalarTokens(params.value, id)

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

        ValueKind.OPEN_BRANCHING -> params.value.let { raw ->
            OpenBranching.of(raw) ?: pipelineConfigError(
                "engine param `open-branching` expects one of ${OpenBranching.entries.joinToString(", ") { it.id }}, " +
                    "got `$raw`",
            )
        }
    } as T

    private fun positiveLong(value: Long): Long {
        if (value <= 0L) pipelineConfigError("engine param `$id` expects a positive integer, got `$value`")
        return value
    }

    private enum class ValueKind(val description: String) {
        CORE_REFINEMENT(CoreRefinementMode.entries.joinToString("|") { it.name.lowercase() }),
        LONG("integer"),
        POSITIVE_LONG("positive integer"),
        INT("integer"),
        DOUBLE("number"),
        BOOLEAN("true|false"),
        STRING("string"),
        VARIABLE_SELECTOR(VarSelectorKind.ids()),
        VALUE_SELECTOR(ValSelectorKind.ids()),
        SOURCES("source,... (prefix - to remove)"),
        SCALAR_AXIS("axis,..."),
        LABELS("label,..."),
        ALLOWANCE("auto|unlimited|<integer>"),
        OPEN_BRANCHING(OpenBranching.entries.joinToString("|") { it.id }),
        AFFINE_PIVOT_ORDER(AffinePivotOrder.entries.joinToString("|") { it.name.lowercase() }),
    }

    internal val allowance: Boolean get() = kind == ValueKind.ALLOWANCE

    // `sets` ties an edit to the value type of its option, so finding the target fixes both type arguments.
    @Suppress("UNCHECKED_CAST")
    internal fun <P> editOf(target: ExecutionOptionTarget<P>): ExecutionOptionEdit<P, T>? =
        uses.firstOrNull { it is ExecutionOptionEdit<*, *> && it.target === target } as ExecutionOptionEdit<P, T>?

    /** Tuning and resource settings, separate from source declarations. */
    companion object {
        // Every option registers here as it is constructed, so this initializes before the first declaration.
        private val declared = linkedMapOf<String, ExecutionOption<*>>()

        internal val backtrack = ExecutionOptionTarget<BacktrackParams>(ExecutionOptionScope.BACKTRACK)

        private const val CAT_GENERAL = "general"
        private const val CAT_PRESOLVE = "presolve"
        private const val CAT_PORTFOLIO = "portfolio"
        private const val CAT_BACKTRACK = "backtrack"
        private const val CAT_LP = "lp"
        private const val CAT_LOCAL_SEARCH = "local-search"
        private const val CAT_ARITHMETIC = "arithmetic"

        private fun bool(
            id: String, category: String, description: String, default: String,
            use: ExecutionOptionUse<Boolean>, vararg more: ExecutionOptionUse<Boolean>,
        ) =
            ExecutionOption<Boolean>(id, ValueKind.BOOLEAN, category, description, default, use, *more)

        private fun int(
            id: String, category: String, description: String, default: String,
            use: ExecutionOptionUse<Int>, vararg more: ExecutionOptionUse<Int>,
        ) =
            ExecutionOption<Int>(id, ValueKind.INT, category, description, default, use, *more)

        private fun long(
            id: String, category: String, description: String, default: String,
            use: ExecutionOptionUse<Long>, vararg more: ExecutionOptionUse<Long>,
        ) =
            ExecutionOption<Long>(id, ValueKind.LONG, category, description, default, use, *more)

        private fun positive(
            id: String, category: String, description: String, default: String,
            use: ExecutionOptionUse<Long>, vararg more: ExecutionOptionUse<Long>,
        ) =
            ExecutionOption<Long>(id, ValueKind.POSITIVE_LONG, category, description, default, use, *more)

        private fun double(
            id: String, category: String, description: String, default: String,
            use: ExecutionOptionUse<Double>, vararg more: ExecutionOptionUse<Double>,
        ) =
            ExecutionOption<Double>(id, ValueKind.DOUBLE, category, description, default, use, *more)

        private fun string(
            id: String, category: String, description: String, default: String,
            use: ExecutionOptionUse<String>, vararg more: ExecutionOptionUse<String>,
        ) =
            ExecutionOption<String>(id, ValueKind.STRING, category, description, default, use, *more)

        private fun allowance(
            id: String, category: String, description: String, default: String,
            use: ExecutionOptionUse<Long?>, vararg more: ExecutionOptionUse<Long?>,
        ) =
            ExecutionOption<Long?>(id, ValueKind.ALLOWANCE, category, description, default, use, *more)

        private fun axis(
            id: String, category: String, description: String, default: String,
            use: ExecutionOptionUse<List<AxisToken>>, vararg more: ExecutionOptionUse<List<AxisToken>>,
        ) =
            ExecutionOption<List<AxisToken>>(id, ValueKind.SCALAR_AXIS, category, description, default, use, *more)

        /** Stop after supported source or finite preparation without constructing search workers. */
        val dryRunPresolve: ExecutionOption<Boolean> = bool(
            "dry-run-presolve", CAT_GENERAL,
            "Stop after preparation and print a presolve summary without solving.", "false",
            SOURCE_BOUNDARY,
        )

        /** Ordering of pivots during source affine elimination. */
        val affinePivotOrder: ExecutionOption<AffinePivotOrder> = ExecutionOption(
            "affine-pivot-order", ValueKind.AFFINE_PIVOT_ORDER, CAT_PRESOLVE,
            "Pivot ordering during source affine elimination.", "markowitz",
            PRESOLVE,
        )

        /** Minimum relative gain that keeps a presolve round active. */
        val presolveAbortFraction: ExecutionOption<Double> = double(
            "presolve-abort-fraction", CAT_PRESOLVE,
            "Minimum relative reduction required to continue another presolve round.", "0.001",
            PRESOLVE,
        )

        /** Maximum presolve rounds. */
        val presolveMaxRounds: ExecutionOption<Int> = int(
            "presolve-max-rounds", CAT_PRESOLVE, "Maximum number of presolve rounds.", "16 (by --presolve)",
            PRESOLVE,
        )

        /** Per-variable presolve probe allowance. */
        val presolveProbePerVar: ExecutionOption<Int> = int(
            "presolve-probe-per-var", CAT_PRESOLVE, "Maximum presolve probes per variable.", "256 (by --presolve)",
            PRESOLVE,
        )

        /** Total presolve probe allowance. */
        val presolveProbeTotal: ExecutionOption<Int> = int(
            "presolve-probe-total", CAT_PRESOLVE,
            "Total presolve probe budget across all variables.", "20000 (by --presolve)",
            PRESOLVE,
        )

        /** Shared decision and heuristic instruction allowance; null means unlimited. */
        val nodeLimit: ExecutionOption<Long?> = allowance(
            NODE_LIMIT_KEY, CAT_GENERAL, "Shared decision and heuristic instruction allowance.", "unlimited",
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

        /** Source LP operation ceiling for controlled comparisons. */
        val sourceLpOperations: ExecutionOption<Int> = int(
            "source-lp-operations", CAT_LP, "Maximum source LP operations per solve.", "unlimited",
            SOURCE_LP,
        )

        /** Checked source cuts in numerical and open integer feasibility traversal. */
        val sourceCuts: ExecutionOption<Boolean> = bool(
            "source-cuts", CAT_LP,
            "Enable checked source cuts in numerical companions and open integer feasibility.", "true",
            SOURCE_CUTS,
        )

        /** Native polynomial or function arithmetic work; null means unlimited. */
        val nraWorkLimit: ExecutionOption<Long?> = allowance(
            "nra-work-limit", CAT_ARITHMETIC,
            "Polynomial and transcendental real arithmetic work allowance.", "unlimited",
            POLYNOMIAL,
        )

        /** Dense polynomial coefficient capacity; null means unlimited. */
        val nraDenseCoefficients: ExecutionOption<Long?> = allowance(
            "nra-dense-coefficients", CAT_ARITHMETIC, "Dense polynomial coefficient representation cap.", "65536",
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

        /** Shared open traversal restart cadence. */
        val sharedRestart: ExecutionOption<Long> = long(
            "shared-restart", CAT_ARITHMETIC,
            "Restart cadence in shared decisions for open arithmetic traversal.", "auto",
            OPEN_LINEAR,
        )

        /** Open traversal branch policy. */
        val openBranching: ExecutionOption<OpenBranching> = ExecutionOption(
            "open-branching", ValueKind.OPEN_BRANCHING, CAT_ARITHMETIC,
            "Boolean branching policy for open arithmetic traversal.", "auto",
            OPEN_LINEAR,
        )

        /** Incremental source assertions and explained interval propagation in open linear traversal. */
        val openLinearIncremental: ExecutionOption<Boolean> = bool(
            "open-linear-incremental", CAT_ARITHMETIC,
            "Use incremental assertions and explained interval propagation in open linear search.", "true",
            SOURCE_BOUNDARY, OPEN_LINEAR,
        )

        /** The `max-decisions` execution setting. */
        val maxDecisions: ExecutionOption<Long> = long(
            "max-decisions", CAT_BACKTRACK, "Maximum branching decisions per backtrack worker.", "unlimited",
            OPEN_STRATEGY, backtrack.sets { copy(maxDecisions = it) },
        )

        /** Strictly positive Luby restart unit. */
        val luby: ExecutionOption<Long> = positive(
            "luby", CAT_BACKTRACK, "Luby restart sequence base unit in conflicts (must be > 0).", "per-arm",
            backtrack.sets { copy(lubyRestartBase = it) },
        )

        /** The `adaptive-restart` execution setting. */
        val adaptiveRestart: ExecutionOption<Boolean> = bool(
            "adaptive-restart", CAT_BACKTRACK, "Enable Glucose-style LBD adaptive restarts.", "per-arm",
            backtrack.sets { copy(adaptiveRestart = it) },
        )

        /** The `ema-restart` execution setting. */
        val emaRestart: ExecutionOption<Boolean> = bool(
            "ema-restart", CAT_BACKTRACK, "Enable exponential moving average (EMA) restart schedule.", "per-arm",
            backtrack.sets { copy(emaRestart = it) },
        )

        /** The `phase-saving` execution setting. */
        val phaseSaving: ExecutionOption<Boolean> = bool(
            "phase-saving", CAT_BACKTRACK,
            "Reuse each variable's previous assigned polarity/value on branch.", "per-arm",
            backtrack.sets { copy(phaseSaving = it) },
        )

        /** The `target-phasing` execution setting. */
        val targetPhasing: ExecutionOption<Boolean> = bool(
            "target-phasing", CAT_BACKTRACK,
            "Guide polarity toward the deepest trail assignment reached so far.", "per-arm",
            backtrack.sets { copy(targetPhasing = it) },
        )

        /** The `solution-phasing` execution setting. */
        val solutionPhasing: ExecutionOption<Boolean> = bool(
            "solution-phasing", CAT_BACKTRACK, "Bias branching values toward the best incumbent solution.", "per-arm",
            backtrack.sets { copy(solutionPhasing = it) },
        )

        /** The `rephase-interval` execution setting. */
        val rephaseInterval: ExecutionOption<Long> = long(
            "rephase-interval", CAT_BACKTRACK, "Conflict interval between periodic polarity rephasing passes.", "1000",
            backtrack.sets { copy(rephaseInterval = it) },
        )

        /** The `max-learned` execution setting. */
        val maxLearned: ExecutionOption<Int> = int(
            "max-learned", CAT_BACKTRACK,
            "Maximum retained learned clauses before clause-database reduction.", "per-arm",
            OPEN_LINEAR, backtrack.sets { copy(maxLearnedClauses = it) },
        )

        /** The `learned-memory-work` execution setting. */
        val learnedMemoryWork: ExecutionOption<Long> = long(
            "learned-memory-work", CAT_BACKTRACK,
            "Visit allowance per learned-store cleanup attempt.", "65536",
            backtrack.sets { copy(learnedMemoryWork = it) },
        )

        /** The `learned-memory-scratch-bytes` execution setting. */
        val learnedMemoryScratchBytes: ExecutionOption<Long> = long(
            "learned-memory-scratch-bytes", CAT_BACKTRACK,
            "Scratch byte budget per learned-store cleanup attempt.", "1048576",
            backtrack.sets { copy(learnedMemoryScratchBytes = it) },
        )

        /** The `lbd-glue` execution setting. */
        val lbdGlue: ExecutionOption<Int> = int(
            "lbd-glue", CAT_BACKTRACK, "Maximum LBD for learned clauses protected permanently as glue.", "2",
            OPEN_LINEAR, backtrack.sets { copy(lbdGlueThreshold = it) },
        )

        /** The `tiered-db` execution setting. */
        val tieredDb: ExecutionOption<Boolean> = bool(
            "tiered-db", CAT_BACKTRACK, "Use three-tier (core/mid/local) learned-clause management.", "per-arm",
            backtrack.sets { copy(tieredLearnedDb = it) },
        )

        /** The `mid-lbd` execution setting. */
        val midLbd: ExecutionOption<Int> = int(
            "mid-lbd", CAT_BACKTRACK, "Maximum LBD for mid-tier learned clauses.", "6",
            backtrack.sets { copy(midLbdThreshold = it) },
        )

        /** The `vivification` execution setting. */
        val vivification: ExecutionOption<Boolean> = bool(
            "vivification", CAT_BACKTRACK, "Enable learned-clause vivification during inprocessing.", "per-arm",
            backtrack.sets { copy(vivification = it) },
        )

        /** The `vivify-batch` execution setting. */
        val vivifyBatch: ExecutionOption<Int> = int(
            "vivify-batch", CAT_BACKTRACK, "Maximum clauses checked per vivification slice.", "256",
            backtrack.sets { copy(vivifyBatch = it) },
        )

        /** The `subsumption` execution setting. */
        val subsumption: ExecutionOption<Boolean> = bool(
            "subsumption", CAT_BACKTRACK, "Enable learned-clause subsumption and self-subsuming resolution.", "per-arm",
            backtrack.sets { copy(subsumption = it) },
        )

        /** The `subsume-batch` execution setting. */
        val subsumeBatch: ExecutionOption<Int> = int(
            "subsume-batch", CAT_BACKTRACK, "Maximum clauses checked per subsumption slice.", "1024",
            backtrack.sets { copy(subsumeBatch = it) },
        )

        /** The `inprocessing-cadence` execution setting. */
        val inprocessingCadence: ExecutionOption<Int> = int(
            "inprocessing-cadence", CAT_BACKTRACK, "Restart cadence between inprocessing simplification slices.", "1",
            backtrack.sets { copy(inprocessingCadence = it) },
        )

        /** Enable stable-ID permanent-root clause simplification. */
        val rootSimplification: ExecutionOption<Boolean> = bool(
            "root-simplification", CAT_BACKTRACK, "Enable permanent-root clause simplification at level 0.", "per-arm",
            backtrack.sets { copy(rootSimplification = it) },
        )

        /** Maximum clauses examined per root simplification slice. */
        val rootSimplifyBatch: ExecutionOption<Int> = int(
            "root-simplify-batch", CAT_BACKTRACK, "Maximum clauses examined per root simplification slice.", "256",
            backtrack.sets { copy(rootSimplifyBatch = it) },
        )

        /** Failed-literal probes per scheduled restart; zero disables probing. */
        val rootProbeBatch: ExecutionOption<Int> = int(
            "root-probe-batch", CAT_BACKTRACK, "Failed-literal probes per scheduled restart; 0 disables probing.", "0",
            backtrack.sets { copy(rootProbeBatch = it) },
        )

        /** Capture conditional binaries from consistent probes without changing failed-literal probing. */
        val rootProbeImplications: ExecutionOption<Boolean> = bool(
            "root-probe-implications", CAT_BACKTRACK,
            "Record conditional binary implications from consistent root probes.", "true",
            backtrack.sets { copy(rootProbeImplications = it) },
        )

        /** Skip global Native probes without a root fact or known binary propagation opportunity. */
        val rootProbeBinaryGate: ExecutionOption<Boolean> = bool(
            "root-probe-binary-gate", CAT_BACKTRACK,
            "Skip native root probes without known binary propagation opportunities.", "false",
            backtrack.sets { copy(rootProbeBinaryGate = it) },
        )

        /** Prefer learned Boolean General neighborhoods without root facts or known binaries. */
        val rootProbeGeneralGate: ExecutionOption<Boolean> = bool(
            "root-probe-general-gate", CAT_BACKTRACK,
            "Prefer learned Boolean neighborhoods during root probing.", "false",
            backtrack.sets { copy(rootProbeGeneralGate = it) },
        )

        /** Maximum propagation work per root probe. */
        val rootProbeWork: ExecutionOption<Long> = positive(
            "root-probe-work", CAT_BACKTRACK, "Maximum propagation work charged to a single root probe.", "8192",
            backtrack.sets { copy(rootProbeWork = it) },
        )

        /** Containing work ceiling for one scheduled simplification slice. */
        val inprocessingWork: ExecutionOption<Long> = long(
            "inprocessing-work", CAT_BACKTRACK, "Total work cap for one scheduled inprocessing slice.", "unlimited",
            backtrack.sets { copy(inprocessingWork = it) },
        )

        /** Cheap root scan work ceiling. */
        val inprocessingRootWork: ExecutionOption<Long> = long(
            "inprocessing-root-work", CAT_BACKTRACK, "Work cap for root-level scan during inprocessing.", "unlimited",
            backtrack.sets { copy(inprocessingProbeWork = it) },
        )

        /** Failed-literal probe work ceiling. */
        val inprocessingProbeWork: ExecutionOption<Long> = long(
            "inprocessing-probe-work", CAT_BACKTRACK,
            "Work cap for failed-literal probing inside inprocessing.", "unlimited",
            backtrack.sets { copy(inprocessingProbeWork = it) },
        )

        /** Non-inprocessing work between optional probing slices; zero follows the shared root trigger. */
        val inprocessingProbeInterval: ExecutionOption<Long> = long(
            "inprocessing-probe-interval", CAT_BACKTRACK,
            "Non-inprocessing work between probing slices (0 follows shared root trigger).", "0",
            backtrack.sets { copy(inprocessingProbeInterval = it) },
        )

        /** Subsumption preparation and matching work ceiling. */
        val inprocessingSubsumeWork: ExecutionOption<Long> = long(
            "inprocessing-subsume-work", CAT_BACKTRACK, "Work cap for subsumption inside inprocessing.", "unlimited",
            backtrack.sets { copy(inprocessingSubsumeWork = it) },
        )

        /** Vivification work ceiling. */
        val inprocessingVivifyWork: ExecutionOption<Long> = long(
            "inprocessing-vivify-work", CAT_BACKTRACK, "Work cap for vivification inside inprocessing.", "unlimited",
            backtrack.sets { copy(inprocessingVivifyWork = it) },
        )

        /** Non-inprocessing work between safe-root opportunities; zero disables the trigger. */
        val inprocessingInterval: ExecutionOption<Long> = long(
            "inprocessing-interval", CAT_BACKTRACK,
            "Non-inprocessing work between safe-root opportunities (0 disables).", "0",
            backtrack.sets { copy(inprocessingInterval = it) },
        )

        /** Learned-clause growth between safe-root opportunities; zero disables the trigger. */
        val inprocessingGrowth: ExecutionOption<Int> = int(
            "inprocessing-growth", CAT_BACKTRACK,
            "Learned-clause count growth triggering inprocessing (0 disables).", "0",
            backtrack.sets { copy(inprocessingGrowth = it) },
        )

        /** Non-inprocessing work required after a simplification attempt. */
        val inprocessingCooldown: ExecutionOption<Long> = long(
            "inprocessing-cooldown", CAT_BACKTRACK,
            "Minimum non-inprocessing work required after an inprocessing attempt.", "0",
            backtrack.sets { copy(inprocessingCooldown = it) },
        )

        /** Non-inprocessing work after the first complete root before optional slices. */
        val inprocessingWarmupWork: ExecutionOption<Long> = long(
            "inprocessing-warmup-work", CAT_BACKTRACK,
            "Non-inprocessing warmup work before optional inprocessing runs (0 disables).", "0",
            backtrack.sets { copy(inprocessingWarmupWork = it) },
        )

        /** The `lp-auto-off-reprobe` execution setting. */
        val lpAutoOffReprobe: ExecutionOption<Boolean> = bool(
            "lp-auto-off-reprobe", CAT_LP, "Re-probe LP relaxation periodically after auto-shutoff.", "true",
            backtrack.sets { copy(lpPlan = lpPlan.copy(autoOffReprobe = it)) },
        )

        /** The `lp-component-split` execution setting. */
        val lpComponentSplit: ExecutionOption<Boolean> = bool(
            "lp-component-split", CAT_LP, "Decompose the LP relaxation into disconnected variable components.", "true",
            backtrack.sets { copy(lpPlan = lpPlan.copy(componentSplit = it)) },
        )

        /** The `lp-component-reuse` execution setting. */
        val lpComponentReuse: ExecutionOption<Boolean> = bool(
            "lp-component-reuse", CAT_LP, "Reuse cached basis solutions for unchanged LP components.", "true",
            backtrack.sets { copy(lpPlan = lpPlan.copy(componentReuse = it)) },
        )

        /** The `lp-adaptive-work` execution setting. */
        val lpAdaptiveWork: ExecutionOption<Boolean> = bool(
            "lp-adaptive-work", CAT_LP,
            "Scale LP relaxation work adaptively from recent bound-tightening yield.", "true",
            backtrack.sets { copy(lpPlan = lpPlan.copy(boundAdaptiveWork = it)) },
        )

        /** The `lp-branching` execution setting. */
        val lpBranching: ExecutionOption<Boolean> = bool(
            "lp-branching", CAT_LP, "Use LP fractional values to guide integer branching.", "true",
            backtrack.sets { copy(lpPlan = lpPlan.copy(branching = it)) },
        )

        /** The `lp-directional-advice` execution setting. */
        val lpDirectionalAdvice: ExecutionOption<Boolean> = bool(
            "lp-directional-advice", CAT_LP, "Use LP directional probes to choose branch polarity.", "true",
            backtrack.sets { copy(lpDirectionalAdvice = it) },
        )

        /** The `lp-root-cuts` execution setting. */
        val lpRootCuts: ExecutionOption<Boolean> = bool(
            "lp-root-cuts", CAT_LP, "Generate cutting planes at the root LP relaxation.", "true",
            backtrack.sets { copy(lpPlan = lpPlan.copy(rootCutHarvest = it)) },
        )

        /** The `pb-learning` execution setting. */
        val pbLearning: ExecutionOption<Boolean> = bool(
            "pb-learning", CAT_BACKTRACK, "Enable pseudo-Boolean cutting-planes conflict learning.", "auto",
            backtrack.sets { copy(pbLearning = it) },
        )

        /** The `integer-row-learning` execution setting. */
        val integerRowLearning: ExecutionOption<Boolean> = bool(
            "integer-row-learning", CAT_BACKTRACK, "Enable integer linear-row conflict learning.", "auto",
            backtrack.sets { copy(integerRowLearning = it) },
        )

        /** Admit optional derived integer rows independently of integer decision naming and derivation. */
        val integerRowAdmission: ExecutionOption<Boolean> = bool(
            "integer-row-admission", CAT_BACKTRACK,
            "Attach derived integer rows (false keeps first-UIP clauses only).", "true",
            backtrack.sets { copy(integerRowAdmission = it) },
        )

        /** Allow retained integer rows to supply arithmetic reasons and conflict seeds. */
        val integerRowReuse: ExecutionOption<Boolean> = bool(
            "integer-row-reuse", CAT_BACKTRACK,
            "Allow retained integer rows to participate as sources for later cuts.", "true",
            backtrack.sets { copy(integerRowReuse = it) },
        )

        /** Per-conflict work allowance for integer row learning. */
        val arithmeticLearningWork: ExecutionOption<Long> = long(
            "arithmetic-learning-work", CAT_BACKTRACK,
            "Per-conflict word-priced work cap for cutting-planes conflict analysis.", "262144",
            backtrack.sets(::requireLearningAllowance) { copy(arithmeticLearningWork = it) },
        )

        /** Per-conflict cumulative modeled allocation allowance for integer row learning. */
        val arithmeticLearningAllocationBytes: ExecutionOption<Long> = long(
            "arithmetic-learning-allocation-bytes", CAT_BACKTRACK,
            "Per-conflict modeled allocation byte cap for cutting-planes learning.", "8388608",
            backtrack.sets(::requireLearningAllowance) { copy(arithmeticLearningAllocationBytes = it) },
        )

        /** Prefer lower measured propagation-family work with bounded queue bypasses. */
        val costAwarePropagation: ExecutionOption<Boolean> = bool(
            "cost-aware-propagation", CAT_BACKTRACK,
            "Order propagation worklist by measured propagator family cost.", "false",
            backtrack.sets { copy(costAwarePropagation = it) },
        )

        /** The `objective-guided-values` execution setting. */
        val objectiveGuidedValues: ExecutionOption<Boolean> = bool(
            "objective-guided-values", CAT_BACKTRACK, "Bias value selection toward improving the objective.", "per-arm",
            backtrack.sets { copy(objectiveGuidedValues = it) },
        )

        /** The `var-selector` execution setting. */
        val variableSelector: ExecutionOption<VarSelectorKind> = ExecutionOption(
            "var-selector", ValueKind.VARIABLE_SELECTOR, CAT_BACKTRACK,
            "Branching variable selection heuristic.", "per-arm",
            backtrack.sets { copy(variableSelector = it.selector(randomSeed)) }, BACKTRACK_SELECTORS,
        )

        /** The `val-selector` execution setting. */
        val valueSelector: ExecutionOption<ValSelectorKind> = ExecutionOption(
            "val-selector", ValueKind.VALUE_SELECTOR, CAT_BACKTRACK, "Branching value selection heuristic.", "per-arm",
            backtrack.sets { copy(valueSelector = it.selector()) }, BACKTRACK_SELECTORS,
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

        /** The `noise` execution setting. */
        val noise: ExecutionOption<Double> = double(
            "noise", CAT_LOCAL_SEARCH,
            "Random-walk noise probability for WalkSAT / CBLS local search.", "0.05 (cbls) / 0.5 (walksat)",
            LOCAL_SEARCH,
        )

        /** The `cb` execution setting. */
        val cb: ExecutionOption<Double> = double(
            "cb", CAT_LOCAL_SEARCH, "Break-score exponent for ProbSAT acceptance.", "2.06",
            LOCAL_SEARCH,
        )

        /** The `initial-temp` execution setting. */
        val initialTemp: ExecutionOption<Double> = double(
            "initial-temp", CAT_LOCAL_SEARCH, "Initial temperature for simulated annealing acceptance.", "1.0",
            LOCAL_SEARCH,
        )

        /** The `cooling-rate` execution setting. */
        val coolingRate: ExecutionOption<Double> = double(
            "cooling-rate", CAT_LOCAL_SEARCH,
            "Geometric temperature decay multiplier for simulated annealing.", "0.999",
            LOCAL_SEARCH,
        )

        /** The `min-temp` execution setting. */
        val minTemp: ExecutionOption<Double> = double(
            "min-temp", CAT_LOCAL_SEARCH, "Minimum temperature floor for simulated annealing.", "0.001",
            LOCAL_SEARCH,
        )

        /** The `smooth-prob` execution setting. */
        val smoothProb: ExecutionOption<Double> = double(
            "smooth-prob", CAT_LOCAL_SEARCH, "Probability of smoothing constraint weights on local minima.", "0.4",
            LOCAL_SEARCH,
        )

        /** The `smooth-factor` execution setting. */
        val smoothFactor: ExecutionOption<Double> = double(
            "smooth-factor", CAT_LOCAL_SEARCH,
            "Multiplicative factor applied during constraint weight smoothing.", "0.8",
            LOCAL_SEARCH,
        )

        /** The `tabu-tenure` execution setting. */
        val tabuTenure: ExecutionOption<Int> = int(
            "tabu-tenure", CAT_LOCAL_SEARCH, "Number of moves a recently changed variable stays tabu.", "10",
            LOCAL_SEARCH,
        )

        /** The `sources` execution setting. */
        val sources: ExecutionOption<List<AxisToken>> = ExecutionOption(
            "sources", ValueKind.SOURCES, CAT_LOCAL_SEARCH,
            "Local-search neighborhood move sources (e.g. violated,argmin; -name removes).", "per-arm",
            LOCAL_SEARCH,
        )

        /** The `scoring` execution setting. */
        val scoring: ExecutionOption<List<AxisToken>> = axis(
            "scoring", CAT_LOCAL_SEARCH, "Local-search move scoring axis (e.g. cbls.break).", "per-arm",
            LOCAL_SEARCH,
        )

        /** The `acceptance` execution setting. */
        val acceptance: ExecutionOption<List<AxisToken>> = axis(
            "acceptance", CAT_LOCAL_SEARCH, "Local-search move acceptance axis (e.g. walksat, sa, probsat).", "per-arm",
            LOCAL_SEARCH,
        )

        /** The `restart` execution setting. */
        val restart: ExecutionOption<List<AxisToken>> = axis(
            "restart", CAT_LOCAL_SEARCH, "Local-search restart / perturbation axis.", "per-arm",
            LOCAL_SEARCH,
        )

        /** The `strategy` execution setting. */
        val strategy: ExecutionOption<String> = string(
            "strategy", CAT_LOCAL_SEARCH,
            "Local-search base recipe preset (e.g. cbls, feasibilityjump, probsat, sa).", "auto",
            LOCAL_SEARCH,
        )

        /** The `arm` execution setting. */
        val localSearchArm: ExecutionOption<String> = string(
            "arm", CAT_PORTFOLIO, "Pin one curated local-search arm by catalog label (e.g. cbls/fixed).", "auto",
            LOCAL_SEARCH,
        )

        /** Explicit local-search objective policies, cycled across the selected worker slots. */
        val objectiveGuidance: ExecutionOption<String> = string(
            "objective-guidance", CAT_LOCAL_SEARCH,
            "Comma-separated local-search objective guidance policies cycled across workers.", "per-arm",
            LOCAL_SEARCH,
        )

        /** The `lambda` execution setting. */
        val lambda: ExecutionOption<Double> = double(
            "lambda", CAT_LOCAL_SEARCH, "Penalty weight balancing constraint violation against objective cost.", "1.0",
            PORTFOLIO,
        )

        /** The `arms` execution setting. */
        val arms: ExecutionOption<Int> = int(
            "arms", CAT_PORTFOLIO,
            "Total portfolio arm pool size (overrides auto-tuning from -p).", "max(6, 2 * cores)",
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

        /** The `clause-share-lbd` execution setting. */
        val clauseShareLbd: ExecutionOption<Int> = int(
            "clause-share-lbd", CAT_PORTFOLIO,
            "Maximum LBD of learned clauses exported to the shared portfolio pool.", "6",
            PORTFOLIO,
        )

        /** The `clause-share-len` execution setting. */
        val clauseShareLen: ExecutionOption<Int> = int(
            "clause-share-len", CAT_PORTFOLIO,
            "Maximum length of learned clauses exported to the shared portfolio pool.", "12",
            PORTFOLIO,
        )

        /** The `slice-work` execution setting. */
        val sliceWork: ExecutionOption<Long> = long(
            "slice-work", CAT_PORTFOLIO, "Initial single-core portfolio slice work budget.", "5000",
            PORTFOLIO,
        )

        /** The `slice-max-work` execution setting. */
        val sliceMaxWork: ExecutionOption<Long> = long(
            "slice-max-work", CAT_PORTFOLIO, "Maximum single-core portfolio slice work budget.", "150000",
            PORTFOLIO,
        )

        /** The `slice-growth` execution setting. */
        val sliceGrowth: ExecutionOption<Double> = double(
            "slice-growth", CAT_PORTFOLIO, "Geometric growth multiplier applied to portfolio slice work.", "1.5",
            PORTFOLIO,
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

        /** Allow the curated bounded core worker before the first incumbent. Default false. */
        val coreEarly: ExecutionOption<Boolean> = bool(
            "core-early", CAT_PORTFOLIO,
            "Run bounded core-guided optimization worker before the first incumbent.", "false",
            PORTFOLIO,
        )

        /** Apply automatic bounded root defaults in eligible curated satisfaction pools. Defaults to true. */
        val rootMaintenance: ExecutionOption<Boolean> = bool(
            "root-maintenance", CAT_PORTFOLIO,
            "Enable automatic bounded root defaults in curated satisfaction pools.", "true",
            PORTFOLIO,
        )

        /** Select bounded private objective-core refinement. Default [CoreRefinementMode.AUTO]. */
        val coreRefinement: ExecutionOption<CoreRefinementMode> = ExecutionOption(
            "core-refinement", ValueKind.CORE_REFINEMENT, CAT_PORTFOLIO,
            "Bounded refinement mode for objective-core queries.", "auto",
            PORTFOLIO,
        )

        /** Active companion lifetime in milliseconds, contained by the ordinary solve deadline. */
        val companionActiveMillis: ExecutionOption<Long> = long(
            "companion-active-ms", CAT_PORTFOLIO, "Active lifetime in ms for portfolio companion workers.", "4000",
            PORTFOLIO,
        )

        /** Stream physical phase and lifecycle progress independently of deterministic work diagnostics. */
        val portfolioProgress: ExecutionOption<Boolean> = bool(
            "portfolio-progress", CAT_PORTFOLIO, "Emit portfolio phase and lifecycle progress diagnostics.", "false",
            OPEN_STRATEGY, PORTFOLIO,
        )

        /** The `phase-retention` execution setting. */
        val phaseRetention: ExecutionOption<Double> = double(
            "phase-retention", CAT_PORTFOLIO,
            "Fraction of saved phases retained when reseeding portfolio workers.", "0.25",
            PORTFOLIO,
        )

        /** Opt-in retained proof coverage share in [0.5, 1] for curated single-core finite optimization. */
        val portfolioProofShare: ExecutionOption<Double> = double(
            "portfolio-proof-share", CAT_PORTFOLIO,
            "Proof-coverage share in [0.5, 1] for single-core optimization portfolios.", "auto",
            PORTFOLIO_PROOF,
        )

        /** Override disjoint task admission; omission permits eligible native first-fail satisfaction queries. */
        val booleanProofTasks: ExecutionOption<Boolean> = bool(
            "boolean-proof-tasks", CAT_PORTFOLIO,
            "Enable or disable disjoint Boolean proof tasks in single-core portfolios.", "auto",
            PORTFOLIO_PROOF,
        )

        /** The `reseed-stale-threshold` execution setting. */
        val reseedStaleThreshold: ExecutionOption<Int> = int(
            "reseed-stale-threshold", CAT_PORTFOLIO, "Stale slices before reseeding a portfolio worker.", "3",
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
        val backtrackArmsByLabel: ExecutionOption<List<String>> = ExecutionOption(
            "bt-arm", ValueKind.LABELS, CAT_PORTFOLIO,
            "Pin named backtrack arms by catalog label (comma-separated).", "auto",
            BACKTRACK_POOL,
        )

        /** All registered execution options in declaration order. */
        val entries: List<ExecutionOption<*>> get() = byId.values.toList()

        internal val byId: Map<String, ExecutionOption<*>> get() = declared
    }
}

// Checked when a plan reads the option, not when it is decoded: `validateKnown` rejects every value that fails to
// decode, also on a route that never reads it.
private fun requireLearningAllowance(value: Long) {
    if (value < 0) pipelineConfigError("arithmetic learning allowances must be non-negative")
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
    internal val numericalCompletion: Boolean,
) {
    /** Capture typed settings. Library callers need no frontend strings or consumption ordering. */
    constructor(vararg settings: ExecutionSetting<*>) : this(
        captureSettings(settings),
        null,
        emptyList(),
        false,
    )

    /** Restrict finite workers to numerical continuous completion without changing tuning or allowances. */
    fun withNumericalCompletion(): ExecutionOptions = ExecutionOptions(values, malformed, originalPairs, true)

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
            numericalCompletion,
        )
    }

    internal fun overriddenBy(other: ExecutionOptions): ExecutionOptions = ExecutionOptions(
        values + other.values,
        other.malformed ?: malformed,
        originalPairs + other.originalPairs,
        numericalCompletion || other.numericalCompletion,
    )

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
                        false,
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
                    OptionValue.Invalid("conflicting engine param `$key`", configuration = true)
                } else if (option?.allowance == true && value.lowercase() == "auto") {
                    OptionValue.Automatic
                } else if (option == null) {
                    OptionValue.Valid(Unit)
                } else {
                    try {
                        OptionValue.Valid(option.decode(EngineParams(key, value)))
                    } catch (failure: PipelineConfigException) {
                        OptionValue.Invalid(requireNotNull(failure.message), configuration = true)
                    } catch (failure: IllegalArgumentException) {
                        OptionValue.Invalid(requireNotNull(failure.message), configuration = false)
                    }
                }
            }
            return ExecutionOptions(values, null, captured, false)
        }

        private fun captureSettings(settings: Array<out ExecutionSetting<*>>): Map<String, OptionValue> {
            val values = linkedMapOf<String, OptionValue>()
            for (setting in settings) {
                val previous = values[setting.option.id]
                val value = setting.value
                values[setting.option.id] = if (setting.option.allowance && previous != null &&
                    (previous !is OptionValue.Valid || value !is OptionValue.Valid || previous.value != value.value)
                ) {
                    OptionValue.Invalid("conflicting engine param `${setting.option.id}`", configuration = true)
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
    class Invalid(val message: String, val configuration: Boolean) : OptionValue() {
        fun reject(): Nothing {
            if (configuration) pipelineConfigError(message)
            throw IllegalArgumentException(message)
        }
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
