package com.eignex.klause.solver.pipeline

import com.eignex.klause.localsearch.strategy.AxisEdits
import com.eignex.klause.localsearch.strategy.AxisToken
import com.eignex.klause.meta.coreguided.CoreRefinementMode
import com.eignex.klause.presolve.AffinePivotOrder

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
) {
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
    internal fun decode(params: EngineParams): T? = when (kind) {
        ValueKind.LONG -> params.long(id)

        ValueKind.POSITIVE_LONG -> params.long(id)?.let { positiveLong(it) }

        ValueKind.INT -> params.int(id)

        ValueKind.DOUBLE -> params.double(id)

        ValueKind.BOOLEAN -> params.bool(id)

        ValueKind.STRING -> params.string(id)

        ValueKind.AFFINE_PIVOT_ORDER -> params.string(id)?.let { raw ->
            AffinePivotOrder.entries.firstOrNull { it.name.equals(raw, ignoreCase = true) }
                ?: pipelineConfigError(
                    "engine param `$id` expects " +
                        AffinePivotOrder.entries.joinToString("|") { it.name.lowercase() } + ", got `$raw`",
                )
        }

        ValueKind.CORE_REFINEMENT -> params.string(id)?.let { raw ->
            CoreRefinementMode.entries.firstOrNull { it.name.equals(raw, ignoreCase = true) }
                ?: pipelineConfigError("engine param `$id` expects none|deletion|reasons, got `$raw`")
        }

        ValueKind.VARIABLE_SELECTOR -> params.varSelectorKind(id)

        ValueKind.VALUE_SELECTOR -> params.valSelectorKind(id)

        ValueKind.SOURCES -> params.string(id)?.let { AxisEdits.tokens(it) }

        ValueKind.SCALAR_AXIS -> params.string(id)?.let { scalarTokens(it, id) }

        ValueKind.LABELS -> params.string(id)?.split(",")?.map { it.trim() }?.filter { it.isNotEmpty() }

        ValueKind.ALLOWANCE -> params.string(id)?.let { raw ->
            when (raw.lowercase()) {
                "unlimited" -> null

                else -> raw.toLongOrNull()?.takeIf { it >= 0 }
                    ?: pipelineConfigError(
                        "engine param `$id` expects auto, unlimited or a non-negative integer, got `$raw`",
                    )
            }
        }

        ValueKind.OPEN_BRANCHING -> params.string(id)?.let { raw ->
            OpenBranching.of(raw) ?: pipelineConfigError(
                "engine param `open-branching` expects one of ${OpenBranching.entries.joinToString(", ") { it.id }}, " +
                    "got `$raw`",
            )
        }
    } as T?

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

    /** Tuning and resource settings, separate from source declarations. */
    companion object {
        private const val CAT_GENERAL = "general"
        private const val CAT_PRESOLVE = "presolve"
        private const val CAT_PORTFOLIO = "portfolio"
        private const val CAT_BACKTRACK = "backtrack"
        private const val CAT_LP = "lp"
        private const val CAT_LOCAL_SEARCH = "local-search"
        private const val CAT_ARITHMETIC = "arithmetic"

        /** Stop after supported source or finite preparation without constructing search workers. */
        val dryRunPresolve: ExecutionOption<Boolean> = ExecutionOption(
            "dry-run-presolve",
            ValueKind.BOOLEAN,
            CAT_GENERAL,
            "Stop after preparation and print a presolve summary without solving.",
            "false",
        )

        /** Ordering of pivots during source affine elimination. */
        val affinePivotOrder: ExecutionOption<AffinePivotOrder> = ExecutionOption(
            "affine-pivot-order",
            ValueKind.AFFINE_PIVOT_ORDER,
            CAT_PRESOLVE,
            "Pivot ordering during source affine elimination.",
            "markowitz",
        )

        /** Keep structured readers and binary partitions during affine and structural rewriting. */
        val presolvePreserveStructure: ExecutionOption<Boolean> = ExecutionOption(
            "presolve-preserve-structure",
            ValueKind.BOOLEAN,
            CAT_PRESOLVE,
            "Keep structured factors and binary partitions during affine and structural rewrites.",
            "false",
        )

        /** Factor/entry visit cap per rewrite impact observation; zero disables it. */
        val presolveStructuralImpact: ExecutionOption<Int> = ExecutionOption(
            "presolve-structural-impact",
            ValueKind.INT,
            CAT_PRESOLVE,
            "Visit cap per productive rewrite impact observation; 0 disables it.",
            "0",
        )

        /** Minimum relative gain that keeps a presolve round active. */
        val presolveAbortFraction: ExecutionOption<Double> = ExecutionOption(
            "presolve-abort-fraction",
            ValueKind.DOUBLE,
            CAT_PRESOLVE,
            "Minimum relative reduction required to continue another presolve round.",
            "0.001",
        )

        /** Maximum presolve rounds. */
        val presolveMaxRounds: ExecutionOption<Int> = ExecutionOption(
            "presolve-max-rounds",
            ValueKind.INT,
            CAT_PRESOLVE,
            "Maximum number of presolve rounds.",
            "16 (by --presolve)",
        )

        /** Per-variable presolve probe allowance. */
        val presolveProbePerVar: ExecutionOption<Int> = ExecutionOption(
            "presolve-probe-per-var",
            ValueKind.INT,
            CAT_PRESOLVE,
            "Maximum presolve probes per variable.",
            "256 (by --presolve)",
        )

        /** Total presolve probe allowance. */
        val presolveProbeTotal: ExecutionOption<Int> = ExecutionOption(
            "presolve-probe-total",
            ValueKind.INT,
            CAT_PRESOLVE,
            "Total presolve probe budget across all variables.",
            "20000 (by --presolve)",
        )

        /** Shared decision and heuristic instruction allowance; null means unlimited. */
        val nodeLimit: ExecutionOption<Long?> = ExecutionOption(
            "node-limit",
            ValueKind.ALLOWANCE,
            CAT_GENERAL,
            "Shared decision and heuristic instruction allowance.",
            "unlimited",
        )

        /** Native open arithmetic work, independent of the shared node allowance. */
        val openWorkLimit: ExecutionOption<Long?> = ExecutionOption(
            "open-work-limit",
            ValueKind.ALLOWANCE,
            CAT_ARITHMETIC,
            "Open linear arithmetic work limit, separate from node-limit.",
            "unlimited",
        )

        /** Cumulative source LP work, including preparation, numerical advances and certificates. */
        val sourceLpWorkLimit: ExecutionOption<Long?> = ExecutionOption(
            "source-lp-work-limit",
            ValueKind.ALLOWANCE,
            CAT_LP,
            "Cumulative source LP work limit (preparation, advances, and certificates).",
            "unlimited",
        )

        /** Cumulative source preparation, proof replay and modeled retained coverage allocation in bytes. */
        val sourceLpAllocationLimit: ExecutionOption<Long?> = ExecutionOption(
            "source-lp-allocation-limit",
            ValueKind.ALLOWANCE,
            CAT_LP,
            "Cumulative modeled byte limit for source LP preparation and replay.",
            "unlimited",
        )

        /** Source LP operation ceiling for controlled comparisons. */
        val sourceLpOperations: ExecutionOption<Int> = ExecutionOption(
            "source-lp-operations",
            ValueKind.INT,
            CAT_LP,
            "Maximum source LP operations per solve.",
            "unlimited",
        )

        /** Checked source cuts in numerical and open integer feasibility traversal. */
        val sourceCuts: ExecutionOption<Boolean> = ExecutionOption(
            "source-cuts",
            ValueKind.BOOLEAN,
            CAT_LP,
            "Enable checked source cuts in numerical companions and open integer feasibility.",
            "true",
        )

        /** Point-based selection of checked numerical source rows. */
        val sourcePointCuts: ExecutionOption<Boolean> = ExecutionOption(
            "source-point-cuts",
            ValueKind.BOOLEAN,
            CAT_LP,
            "Enable point-based selection of checked numerical source rows.",
            "false",
        )

        /** Advisory integer branching from installed checked numerical cut supports. */
        val sourceCutBranching: ExecutionOption<Boolean> = ExecutionOption(
            "source-cut-branching",
            ValueKind.BOOLEAN,
            CAT_LP,
            "Branch on integer variables supported by installed checked numerical cuts.",
            "false",
        )

        /** Enable, disable or withhold learned numerical-search deductions. */
        internal val sourceProofLearning: ExecutionOption<String> = ExecutionOption(
            "source-proof-learning",
            ValueKind.STRING,
            CAT_LP,
            "Control learned deductions in numerical source search.",
            "automatic",
        )

        /** Choose automatic, source-order or withheld numerical reliability branching. */
        internal val sourceReliabilityBranching: ExecutionOption<String> = ExecutionOption(
            "source-reliability-branching",
            ValueKind.STRING,
            CAT_LP,
            "Select automatic, source-order, or withheld numerical reliability branching.",
            "automatic",
        )

        /** Bounded numerical source-bound aggregation control. */
        val sourceAggregateCuts: ExecutionOption<Boolean> = ExecutionOption(
            "source-aggregate-cuts",
            ValueKind.BOOLEAN,
            CAT_LP,
            "Enable bounded numerical source-bound aggregation cuts.",
            "false",
        )

        internal val sourceRootAcceptedBound: ExecutionOption<Boolean> = ExecutionOption(
            "source-root-accepted-bound",
            ValueKind.BOOLEAN,
            CAT_LP,
            "Retain root accepted source LP bound for numerical optimality checks.",
            "true",
        )

        internal val sourceFractionalMir: ExecutionOption<Boolean> = ExecutionOption(
            "source-fractional-mir",
            ValueKind.BOOLEAN,
            CAT_LP,
            "Enable fractional mixed-integer rounding cuts in source LP separation.",
            "auto",
        )

        /** Bounded advisory incumbent completion under the exact companion's existing allowance. */
        val sourceIncumbentCompletion: ExecutionOption<Boolean> = ExecutionOption(
            "source-incumbent-completion",
            ValueKind.BOOLEAN,
            CAT_LP,
            "Enable bounded advisory incumbent completion in source companions.",
            "false",
        )

        /** Opt-in advisory integer center steps within the existing joint repair allowance. */
        val sourceRefutationCenterStep: ExecutionOption<Boolean> = ExecutionOption(
            "source-refutation-center-step",
            ValueKind.BOOLEAN,
            CAT_LP,
            "Enable advisory integer center steps during joint source repair.",
            "false",
        )

        /** Invocation-local checked numerical refutation reuse control. */
        val sourceRefutationReuse: ExecutionOption<Boolean> = ExecutionOption(
            "source-refutation-reuse",
            ValueKind.BOOLEAN,
            CAT_LP,
            "Reuse checked numerical refutations within the current solve.",
            "false",
        )

        /** Invocation-local checked numerical unit-prefix deduction control. */
        val sourceRefutationPropagation: ExecutionOption<Boolean> = ExecutionOption(
            "source-refutation-propagation",
            ValueKind.BOOLEAN,
            CAT_LP,
            "Enable checked numerical unit-prefix refutation propagation.",
            "false",
        )

        /** Native polynomial or function arithmetic work; null means unlimited. */
        val nraWorkLimit: ExecutionOption<Long?> = ExecutionOption(
            "nra-work-limit",
            ValueKind.ALLOWANCE,
            CAT_ARITHMETIC,
            "Polynomial and transcendental real arithmetic work allowance.",
            "auto",
        )

        /** Dense polynomial coefficient capacity; null means unlimited. */
        val nraDenseCoefficients: ExecutionOption<Long?> = ExecutionOption(
            "nra-dense-coefficients",
            ValueKind.ALLOWANCE,
            CAT_ARITHMETIC,
            "Dense polynomial coefficient representation cap.",
            "65536",
        )

        /** Polynomial matrix capacity; null means unlimited. */
        val nraMatrixCells: ExecutionOption<Long?> = ExecutionOption(
            "nra-matrix-cells",
            ValueKind.ALLOWANCE,
            CAT_ARITHMETIC,
            "Polynomial matrix cell capacity cap.",
            "auto",
        )

        /** Nonlinear integer candidate attempts; null means unlimited. */
        val niaCandidates: ExecutionOption<Long?> = ExecutionOption(
            "nia-candidates",
            ValueKind.ALLOWANCE,
            CAT_ARITHMETIC,
            "Nonlinear integer candidate completion attempt cap.",
            "1024",
        )

        /** Nonlinear integer heuristic moves; null means unlimited. */
        val niaMoves: ExecutionOption<Long?> = ExecutionOption(
            "nia-moves",
            ValueKind.ALLOWANCE,
            CAT_ARITHMETIC,
            "Nonlinear integer neighborhood heuristic move cap.",
            "256",
        )

        /** Native heuristic proposal cap. */
        val maxFlips: ExecutionOption<Long> = ExecutionOption(
            "max-flips",
            ValueKind.LONG,
            CAT_LOCAL_SEARCH,
            "Maximum local-search flip/move proposals per worker.",
            "unlimited",
        )

        /** Native heuristic and finite traversal instruction cap. */
        val maxInstructions: ExecutionOption<Long> = ExecutionOption(
            "max-instructions",
            ValueKind.LONG,
            CAT_LOCAL_SEARCH,
            "Maximum local-search evaluation instructions per worker.",
            "unlimited",
        )

        /** ALNS destroy and repair iteration cap. */
        val alnsIterations: ExecutionOption<Int> = ExecutionOption(
            "alns-iterations",
            ValueKind.INT,
            CAT_LOCAL_SEARCH,
            "Maximum ALNS destroy-and-repair iterations.",
            "50",
        )

        /** Shared open traversal restart cadence. */
        val sharedRestart: ExecutionOption<Long> = ExecutionOption(
            "shared-restart",
            ValueKind.LONG,
            CAT_ARITHMETIC,
            "Restart cadence in shared decisions for open arithmetic traversal.",
            "auto",
        )

        /** Open traversal branch policy. */
        val openBranching: ExecutionOption<OpenBranching> = ExecutionOption(
            "open-branching",
            ValueKind.OPEN_BRANCHING,
            CAT_ARITHMETIC,
            "Boolean branching policy for open arithmetic traversal.",
            "auto",
        )

        /** Incremental source assertions and explained interval propagation in open linear traversal. */
        val openLinearIncremental: ExecutionOption<Boolean> = ExecutionOption(
            "open-linear-incremental",
            ValueKind.BOOLEAN,
            CAT_ARITHMETIC,
            "Use incremental assertions and explained interval propagation in open linear search.",
            "true",
        )

        /** Optional open Boolean hint producer allowance. */
        val openHintFlips: ExecutionOption<Long> = ExecutionOption(
            "open-hint-flips",
            ValueKind.LONG,
            CAT_ARITHMETIC,
            "Local-search flip budget for open-theory Boolean hint generation.",
            "off",
        )

        /** Splits required before the open Boolean hint producer runs. */
        val openHintMinSplits: ExecutionOption<Long> = ExecutionOption(
            "open-hint-min-splits",
            ValueKind.LONG,
            CAT_ARITHMETIC,
            "Minimum splits before triggering open-theory Boolean hint generation.",
            "128",
        )

        /** The `max-decisions` execution setting. */
        val maxDecisions: ExecutionOption<Long> = ExecutionOption(
            "max-decisions",
            ValueKind.LONG,
            CAT_BACKTRACK,
            "Maximum branching decisions per backtrack worker.",
            "unlimited",
        )

        /** Strictly positive Luby restart unit. */
        val luby: ExecutionOption<Long> = ExecutionOption(
            "luby",
            ValueKind.POSITIVE_LONG,
            CAT_BACKTRACK,
            "Luby restart sequence base unit in conflicts (must be > 0).",
            "per-arm",
        )

        /** The `adaptive-restart` execution setting. */
        val adaptiveRestart: ExecutionOption<Boolean> = ExecutionOption(
            "adaptive-restart",
            ValueKind.BOOLEAN,
            CAT_BACKTRACK,
            "Enable Glucose-style LBD adaptive restarts.",
            "per-arm",
        )

        /** The `ema-restart` execution setting. */
        val emaRestart: ExecutionOption<Boolean> = ExecutionOption(
            "ema-restart",
            ValueKind.BOOLEAN,
            CAT_BACKTRACK,
            "Enable exponential moving average (EMA) restart schedule.",
            "per-arm",
        )

        /** The `mode-switching-restart` execution setting. */
        val modeSwitchingRestart: ExecutionOption<Boolean> = ExecutionOption(
            "mode-switching-restart",
            ValueKind.BOOLEAN,
            CAT_BACKTRACK,
            "Alternate focused and stable search restart modes.",
            "per-arm",
        )

        /** The `phase-saving` execution setting. */
        val phaseSaving: ExecutionOption<Boolean> = ExecutionOption(
            "phase-saving",
            ValueKind.BOOLEAN,
            CAT_BACKTRACK,
            "Reuse each variable's previous assigned polarity/value on branch.",
            "per-arm",
        )

        /** The `target-phasing` execution setting. */
        val targetPhasing: ExecutionOption<Boolean> = ExecutionOption(
            "target-phasing",
            ValueKind.BOOLEAN,
            CAT_BACKTRACK,
            "Guide polarity toward the deepest trail assignment reached so far.",
            "per-arm",
        )

        /** The `solution-phasing` execution setting. */
        val solutionPhasing: ExecutionOption<Boolean> = ExecutionOption(
            "solution-phasing",
            ValueKind.BOOLEAN,
            CAT_BACKTRACK,
            "Bias branching values toward the best incumbent solution.",
            "per-arm",
        )

        /** The `rephase-interval` execution setting. */
        val rephaseInterval: ExecutionOption<Long> = ExecutionOption(
            "rephase-interval",
            ValueKind.LONG,
            CAT_BACKTRACK,
            "Conflict interval between periodic polarity rephasing passes.",
            "1000",
        )

        /** The `max-learned` execution setting. */
        val maxLearned: ExecutionOption<Int> = ExecutionOption(
            "max-learned",
            ValueKind.INT,
            CAT_BACKTRACK,
            "Maximum retained learned clauses before clause-database reduction.",
            "per-arm",
        )

        /** The `learned-memory-bytes` execution setting. */
        val learnedMemoryBytes: ExecutionOption<Long> = ExecutionOption(
            "learned-memory-bytes",
            ValueKind.LONG,
            CAT_BACKTRACK,
            "Soft modeled-byte limit for the learned clause store.",
            "unlimited",
        )

        /** The `learned-memory-work` execution setting. */
        val learnedMemoryWork: ExecutionOption<Long> = ExecutionOption(
            "learned-memory-work",
            ValueKind.LONG,
            CAT_BACKTRACK,
            "Visit allowance per learned-store memory reclamation attempt.",
            "65536",
        )

        /** The `learned-memory-scratch-bytes` execution setting. */
        val learnedMemoryScratchBytes: ExecutionOption<Long> = ExecutionOption(
            "learned-memory-scratch-bytes",
            ValueKind.LONG,
            CAT_BACKTRACK,
            "Scratch byte budget per learned-store memory reclamation attempt.",
            "1048576",
        )

        /** The `lbd-glue` execution setting. */
        val lbdGlue: ExecutionOption<Int> = ExecutionOption(
            "lbd-glue",
            ValueKind.INT,
            CAT_BACKTRACK,
            "Maximum LBD for learned clauses protected permanently as glue.",
            "2",
        )

        /** The `tiered-db` execution setting. */
        val tieredDb: ExecutionOption<Boolean> = ExecutionOption(
            "tiered-db",
            ValueKind.BOOLEAN,
            CAT_BACKTRACK,
            "Use three-tier (core/mid/local) learned-clause management.",
            "per-arm",
        )

        /** The `mid-lbd` execution setting. */
        val midLbd: ExecutionOption<Int> = ExecutionOption(
            "mid-lbd",
            ValueKind.INT,
            CAT_BACKTRACK,
            "Maximum LBD for mid-tier learned clauses.",
            "6",
        )

        /** The `vivification` execution setting. */
        val vivification: ExecutionOption<Boolean> = ExecutionOption(
            "vivification",
            ValueKind.BOOLEAN,
            CAT_BACKTRACK,
            "Enable learned-clause vivification during inprocessing.",
            "per-arm",
        )

        /** The `vivify-batch` execution setting. */
        val vivifyBatch: ExecutionOption<Int> = ExecutionOption(
            "vivify-batch",
            ValueKind.INT,
            CAT_BACKTRACK,
            "Maximum clauses checked per vivification slice.",
            "256",
        )

        /** The `subsumption` execution setting. */
        val subsumption: ExecutionOption<Boolean> = ExecutionOption(
            "subsumption",
            ValueKind.BOOLEAN,
            CAT_BACKTRACK,
            "Enable learned-clause subsumption and self-subsuming resolution.",
            "per-arm",
        )

        /** The `subsume-batch` execution setting. */
        val subsumeBatch: ExecutionOption<Int> = ExecutionOption(
            "subsume-batch",
            ValueKind.INT,
            CAT_BACKTRACK,
            "Maximum clauses checked per subsumption slice.",
            "1024",
        )

        /** The `inprocessing-cadence` execution setting. */
        val inprocessingCadence: ExecutionOption<Int> = ExecutionOption(
            "inprocessing-cadence",
            ValueKind.INT,
            CAT_BACKTRACK,
            "Restart cadence between inprocessing simplification slices.",
            "1",
        )

        /** Enable stable-ID permanent-root clause simplification. */
        val rootSimplification: ExecutionOption<Boolean> = ExecutionOption(
            "root-simplification",
            ValueKind.BOOLEAN,
            CAT_BACKTRACK,
            "Enable permanent-root clause simplification at level 0.",
            "per-arm",
        )

        /** Maximum clauses examined per root simplification slice. */
        val rootSimplifyBatch: ExecutionOption<Int> = ExecutionOption(
            "root-simplify-batch",
            ValueKind.INT,
            CAT_BACKTRACK,
            "Maximum clauses examined per root simplification slice.",
            "256",
        )

        /** Private Boolean work; -1 selects bounded automatic parity admission and zero disables it. */
        val privateRebuildWork: ExecutionOption<Long> = ExecutionOption(
            "private-rebuild-work",
            ValueKind.LONG,
            CAT_BACKTRACK,
            "Private Boolean rebuild work (-1 automatic, 0 disabled).",
            "0",
        )

        /** Private modeled-byte grant, separate from canonical learned-memory scratch. */
        val privateRebuildBytes: ExecutionOption<Long> = ExecutionOption(
            "private-rebuild-bytes",
            ValueKind.LONG,
            CAT_BACKTRACK,
            "Private modeled-byte budget for Boolean rebuilds.",
            "shared",
        )

        /** Failed-literal probes per scheduled restart; zero disables probing. */
        val rootProbeBatch: ExecutionOption<Int> = ExecutionOption(
            "root-probe-batch",
            ValueKind.INT,
            CAT_BACKTRACK,
            "Failed-literal probes per scheduled restart; 0 disables probing.",
            "0",
        )

        /** Capture conditional binaries from consistent probes without changing failed-literal probing. */
        val rootProbeImplications: ExecutionOption<Boolean> = ExecutionOption(
            "root-probe-implications",
            ValueKind.BOOLEAN,
            CAT_BACKTRACK,
            "Record conditional binary implications from consistent root probes.",
            "true",
        )

        /** Skip global Native probes without a root fact or known binary propagation opportunity. */
        val rootProbeBinaryGate: ExecutionOption<Boolean> = ExecutionOption(
            "root-probe-binary-gate",
            ValueKind.BOOLEAN,
            CAT_BACKTRACK,
            "Skip native root probes without known binary propagation opportunities.",
            "false",
        )

        /** Prefer learned Boolean General neighborhoods without root facts or known binaries. */
        val rootProbeGeneralGate: ExecutionOption<Boolean> = ExecutionOption(
            "root-probe-general-gate",
            ValueKind.BOOLEAN,
            CAT_BACKTRACK,
            "Prefer learned Boolean neighborhoods during root probing.",
            "false",
        )

        /** Maximum propagation work per root probe. */
        val rootProbeWork: ExecutionOption<Long> = ExecutionOption(
            "root-probe-work",
            ValueKind.POSITIVE_LONG,
            CAT_BACKTRACK,
            "Maximum propagation work charged to a single root probe.",
            "8192",
        )

        /** Containing work ceiling for one scheduled simplification slice. */
        val inprocessingWork: ExecutionOption<Long> = ExecutionOption(
            "inprocessing-work",
            ValueKind.LONG,
            CAT_BACKTRACK,
            "Total work cap for one scheduled inprocessing slice.",
            "unlimited",
        )

        /** Cheap root scan work ceiling. */
        val inprocessingRootWork: ExecutionOption<Long> = ExecutionOption(
            "inprocessing-root-work",
            ValueKind.LONG,
            CAT_BACKTRACK,
            "Work cap for root-level scan during inprocessing.",
            "unlimited",
        )

        /** Non-inprocessing work between optional probing slices; zero follows the shared root trigger. */
        val inprocessingProbeInterval: ExecutionOption<Long> = ExecutionOption(
            "inprocessing-probe-interval",
            ValueKind.LONG,
            CAT_BACKTRACK,
            "Non-inprocessing work between probing slices (0 follows shared root trigger).",
            "0",
        )

        /** Failed-literal probe work ceiling. */
        val inprocessingProbeWork: ExecutionOption<Long> = ExecutionOption(
            "inprocessing-probe-work",
            ValueKind.LONG,
            CAT_BACKTRACK,
            "Work cap for failed-literal probing inside inprocessing.",
            "unlimited",
        )

        /** Subsumption preparation and matching work ceiling. */
        val inprocessingSubsumeWork: ExecutionOption<Long> = ExecutionOption(
            "inprocessing-subsume-work",
            ValueKind.LONG,
            CAT_BACKTRACK,
            "Work cap for subsumption inside inprocessing.",
            "unlimited",
        )

        /** Vivification work ceiling. */
        val inprocessingVivifyWork: ExecutionOption<Long> = ExecutionOption(
            "inprocessing-vivify-work",
            ValueKind.LONG,
            CAT_BACKTRACK,
            "Work cap for vivification inside inprocessing.",
            "unlimited",
        )

        /** Non-inprocessing work between safe-root opportunities; zero disables the trigger. */
        val inprocessingInterval: ExecutionOption<Long> = ExecutionOption(
            "inprocessing-interval",
            ValueKind.LONG,
            CAT_BACKTRACK,
            "Non-inprocessing work between safe-root opportunities (0 disables).",
            "0",
        )

        /** Learned-clause growth between safe-root opportunities; zero disables the trigger. */
        val inprocessingGrowth: ExecutionOption<Int> = ExecutionOption(
            "inprocessing-growth",
            ValueKind.INT,
            CAT_BACKTRACK,
            "Learned-clause count growth triggering inprocessing (0 disables).",
            "0",
        )

        /** Non-inprocessing work required after a simplification attempt. */
        val inprocessingCooldown: ExecutionOption<Long> = ExecutionOption(
            "inprocessing-cooldown",
            ValueKind.LONG,
            CAT_BACKTRACK,
            "Minimum non-inprocessing work required after an inprocessing attempt.",
            "0",
        )

        /** Non-inprocessing work after the first complete root before optional slices. */
        val inprocessingWarmupWork: ExecutionOption<Long> = ExecutionOption(
            "inprocessing-warmup-work",
            ValueKind.LONG,
            CAT_BACKTRACK,
            "Non-inprocessing warmup work before optional inprocessing runs (0 disables).",
            "0",
        )

        /** The `lp-auto-off-reprobe` execution setting. */
        val lpAutoOffReprobe: ExecutionOption<Boolean> = ExecutionOption(
            "lp-auto-off-reprobe",
            ValueKind.BOOLEAN,
            CAT_LP,
            "Re-probe LP relaxation periodically after auto-shutoff.",
            "true",
        )

        /** The `lp-component-split` execution setting. */
        val lpComponentSplit: ExecutionOption<Boolean> = ExecutionOption(
            "lp-component-split",
            ValueKind.BOOLEAN,
            CAT_LP,
            "Decompose the LP relaxation into disconnected variable components.",
            "true",
        )

        /** The `lp-component-reuse` execution setting. */
        val lpComponentReuse: ExecutionOption<Boolean> = ExecutionOption(
            "lp-component-reuse",
            ValueKind.BOOLEAN,
            CAT_LP,
            "Reuse cached basis solutions for unchanged LP components.",
            "true",
        )

        /** The `lp-adaptive-work` execution setting. */
        val lpAdaptiveWork: ExecutionOption<Boolean> = ExecutionOption(
            "lp-adaptive-work",
            ValueKind.BOOLEAN,
            CAT_LP,
            "Scale LP relaxation work adaptively from recent bound-tightening yield.",
            "true",
        )

        /** The `lp-branching` execution setting. */
        val lpBranching: ExecutionOption<Boolean> = ExecutionOption(
            "lp-branching",
            ValueKind.BOOLEAN,
            CAT_LP,
            "Use LP fractional values to guide integer branching.",
            "true",
        )

        /** The `lp-directional-gains` execution setting. */
        val lpDirectionalGains: ExecutionOption<Boolean> = ExecutionOption(
            "lp-directional-gains",
            ValueKind.BOOLEAN,
            CAT_LP,
            "Score fractional LP branching candidates by directional objective gains.",
            "false",
        )

        /** The `lp-directional-advice` execution setting. */
        val lpDirectionalAdvice: ExecutionOption<Boolean> = ExecutionOption(
            "lp-directional-advice",
            ValueKind.BOOLEAN,
            CAT_LP,
            "Use LP directional probes to choose branch polarity.",
            "true",
        )

        /** The `lp-variable-shaving` execution setting. */
        val lpVariableShaving: ExecutionOption<Boolean> = ExecutionOption(
            "lp-variable-shaving",
            ValueKind.BOOLEAN,
            CAT_LP,
            "Tighten integer bounds via LP reduced-cost / strong shaving probes.",
            "by --lp",
        )

        /** The `lp-root-cuts` execution setting. */
        val lpRootCuts: ExecutionOption<Boolean> = ExecutionOption(
            "lp-root-cuts",
            ValueKind.BOOLEAN,
            CAT_LP,
            "Generate cutting planes at the root LP relaxation.",
            "true",
        )

        /** The `pb-learning` execution setting. */
        val pbLearning: ExecutionOption<Boolean> = ExecutionOption(
            "pb-learning",
            ValueKind.BOOLEAN,
            CAT_BACKTRACK,
            "Enable pseudo-Boolean cutting-planes conflict learning.",
            "auto",
        )

        /** The `integer-row-learning` execution setting. */
        val integerRowLearning: ExecutionOption<Boolean> = ExecutionOption(
            "integer-row-learning",
            ValueKind.BOOLEAN,
            CAT_BACKTRACK,
            "Enable integer linear-row conflict learning.",
            "false",
        )

        /** Admit optional derived integer rows independently of integer decision naming and derivation. */
        val integerRowAdmission: ExecutionOption<Boolean> = ExecutionOption(
            "integer-row-admission",
            ValueKind.BOOLEAN,
            CAT_BACKTRACK,
            "Attach derived integer rows (false keeps first-UIP clauses only).",
            "true",
        )

        /** Allow retained integer rows to supply arithmetic reasons and conflict seeds. */
        val integerRowReuse: ExecutionOption<Boolean> = ExecutionOption(
            "integer-row-reuse",
            ValueKind.BOOLEAN,
            CAT_BACKTRACK,
            "Allow retained integer rows to participate as sources for later cuts.",
            "true",
        )

        /** Per-conflict work allowance for integer row learning. */
        val arithmeticLearningWork: ExecutionOption<Long> = ExecutionOption(
            "arithmetic-learning-work",
            ValueKind.LONG,
            CAT_BACKTRACK,
            "Per-conflict word-priced work cap for cutting-planes conflict analysis.",
            "262144",
        )

        /** Per-conflict cumulative modeled allocation allowance for integer row learning. */
        val arithmeticLearningAllocationBytes: ExecutionOption<Long> = ExecutionOption(
            "arithmetic-learning-allocation-bytes",
            ValueKind.LONG,
            CAT_BACKTRACK,
            "Per-conflict modeled allocation byte cap for cutting-planes learning.",
            "8388608",
        )

        /** Collect bounded propagation and explanation value diagnostics. */
        val propagationAttribution: ExecutionOption<Boolean> = ExecutionOption(
            "propagation-attribution",
            ValueKind.BOOLEAN,
            CAT_BACKTRACK,
            "Collect per-factor-family propagation and explanation diagnostics.",
            "false",
        )

        /** Retry bounded historical Table explanations. */
        val historicalTableReasons: ExecutionOption<Boolean> = ExecutionOption(
            "historical-table-reasons",
            ValueKind.BOOLEAN,
            CAT_BACKTRACK,
            "Enable bounded historical Table explanation retries.",
            "false",
        )

        /** Prefer lower measured propagation-family work with bounded queue bypasses. */
        val costAwarePropagation: ExecutionOption<Boolean> = ExecutionOption(
            "cost-aware-propagation",
            ValueKind.BOOLEAN,
            CAT_BACKTRACK,
            "Order propagation worklist by measured propagator family cost.",
            "false",
        )

        /** Check known redundancy failures before reconstructing sibling historical reasons. */
        val reasonPreflight: ExecutionOption<Boolean> = ExecutionOption(
            "reason-preflight",
            ValueKind.BOOLEAN,
            CAT_BACKTRACK,
            "Preflight redundancy checks before reconstructing historical sibling reasons.",
            "false",
        )

        /** The `pb-objective-cutoff` execution setting. */
        val pbObjectiveCutoff: ExecutionOption<Boolean> = ExecutionOption(
            "pb-objective-cutoff",
            ValueKind.BOOLEAN,
            CAT_BACKTRACK,
            "Enforce incumbent objective cutoffs as native pseudo-Boolean constraints.",
            "false",
        )

        /** The `objective-guided-values` execution setting. */
        val objectiveGuidedValues: ExecutionOption<Boolean> = ExecutionOption(
            "objective-guided-values",
            ValueKind.BOOLEAN,
            CAT_BACKTRACK,
            "Bias value selection toward improving the objective.",
            "per-arm",
        )

        /** The `var-selector` execution setting. */
        val variableSelector: ExecutionOption<VarSelectorKind> = ExecutionOption(
            "var-selector",
            ValueKind.VARIABLE_SELECTOR,
            CAT_BACKTRACK,
            "Branching variable selection heuristic.",
            "per-arm",
        )

        /** The `val-selector` execution setting. */
        val valueSelector: ExecutionOption<ValSelectorKind> = ExecutionOption(
            "val-selector",
            ValueKind.VALUE_SELECTOR,
            CAT_BACKTRACK,
            "Branching value selection heuristic.",
            "per-arm",
        )

        /** The `seed` execution setting. */
        val seed: ExecutionOption<Long> = ExecutionOption(
            "seed",
            ValueKind.LONG,
            CAT_GENERAL,
            "Random seed override for solver workers (see also -r).",
            "0",
        )

        /** The `dry-run-solver` execution setting. */
        val dryRunSolver: ExecutionOption<Boolean> = ExecutionOption(
            "dry-run-solver",
            ValueKind.BOOLEAN,
            CAT_GENERAL,
            "Print the resolved solver / arm configuration to stderr without solving.",
            "false",
        )

        /** The `noise` execution setting. */
        val noise: ExecutionOption<Double> = ExecutionOption(
            "noise",
            ValueKind.DOUBLE,
            CAT_LOCAL_SEARCH,
            "Random-walk noise probability for WalkSAT / CBLS local search.",
            "0.05 (cbls) / 0.5 (walksat)",
        )

        /** The `cb` execution setting. */
        val cb: ExecutionOption<Double> = ExecutionOption(
            "cb",
            ValueKind.DOUBLE,
            CAT_LOCAL_SEARCH,
            "Break-score exponent for ProbSAT acceptance.",
            "2.06",
        )

        /** The `skew-alpha` execution setting. */
        val skewAlpha: ExecutionOption<Double> = ExecutionOption(
            "skew-alpha",
            ValueKind.DOUBLE,
            CAT_LOCAL_SEARCH,
            "Skew parameter for weighted random move selection.",
            "0.0",
        )

        /** The `initial-temp` execution setting. */
        val initialTemp: ExecutionOption<Double> = ExecutionOption(
            "initial-temp",
            ValueKind.DOUBLE,
            CAT_LOCAL_SEARCH,
            "Initial temperature for simulated annealing acceptance.",
            "1.0",
        )

        /** The `cooling-rate` execution setting. */
        val coolingRate: ExecutionOption<Double> = ExecutionOption(
            "cooling-rate",
            ValueKind.DOUBLE,
            CAT_LOCAL_SEARCH,
            "Geometric temperature decay multiplier for simulated annealing.",
            "0.999",
        )

        /** The `min-temp` execution setting. */
        val minTemp: ExecutionOption<Double> = ExecutionOption(
            "min-temp",
            ValueKind.DOUBLE,
            CAT_LOCAL_SEARCH,
            "Minimum temperature floor for simulated annealing.",
            "0.001",
        )

        /** The `smooth-prob` execution setting. */
        val smoothProb: ExecutionOption<Double> = ExecutionOption(
            "smooth-prob",
            ValueKind.DOUBLE,
            CAT_LOCAL_SEARCH,
            "Probability of smoothing constraint weights on local minima.",
            "0.4",
        )

        /** The `smooth-factor` execution setting. */
        val smoothFactor: ExecutionOption<Double> = ExecutionOption(
            "smooth-factor",
            ValueKind.DOUBLE,
            CAT_LOCAL_SEARCH,
            "Multiplicative factor applied during constraint weight smoothing.",
            "0.8",
        )

        /** The `tabu-tenure` execution setting. */
        val tabuTenure: ExecutionOption<Int> = ExecutionOption(
            "tabu-tenure",
            ValueKind.INT,
            CAT_LOCAL_SEARCH,
            "Number of moves a recently changed variable stays tabu.",
            "10",
        )

        /** The `sources` execution setting. */
        val sources: ExecutionOption<List<AxisToken>> = ExecutionOption(
            "sources",
            ValueKind.SOURCES,
            CAT_LOCAL_SEARCH,
            "Local-search neighborhood move sources (e.g. violated,argmin; -name removes).",
            "per-arm",
        )

        /** The `scoring` execution setting. */
        val scoring: ExecutionOption<List<AxisToken>> = ExecutionOption(
            "scoring",
            ValueKind.SCALAR_AXIS,
            CAT_LOCAL_SEARCH,
            "Local-search move scoring axis (e.g. cbls.break).",
            "per-arm",
        )

        /** The `acceptance` execution setting. */
        val acceptance: ExecutionOption<List<AxisToken>> = ExecutionOption(
            "acceptance",
            ValueKind.SCALAR_AXIS,
            CAT_LOCAL_SEARCH,
            "Local-search move acceptance axis (e.g. walksat, sa, probsat).",
            "per-arm",
        )

        /** The `restart` execution setting. */
        val restart: ExecutionOption<List<AxisToken>> = ExecutionOption(
            "restart",
            ValueKind.SCALAR_AXIS,
            CAT_LOCAL_SEARCH,
            "Local-search restart / perturbation axis.",
            "per-arm",
        )

        /** The `strategy` execution setting. */
        val strategy: ExecutionOption<String> = ExecutionOption(
            "strategy",
            ValueKind.STRING,
            CAT_LOCAL_SEARCH,
            "Local-search base recipe preset (e.g. cbls, feasibilityjump, probsat, sa).",
            "auto",
        )

        /** The `arm` execution setting. */
        val localSearchArm: ExecutionOption<String> = ExecutionOption(
            "arm",
            ValueKind.STRING,
            CAT_PORTFOLIO,
            "Pin one curated local-search arm by catalog label (e.g. cbls/fixed).",
            "auto",
        )

        /** Explicit local-search objective policies, cycled across the selected worker slots. */
        val objectiveGuidance: ExecutionOption<String> = ExecutionOption(
            "objective-guidance",
            ValueKind.STRING,
            CAT_LOCAL_SEARCH,
            "Comma-separated local-search objective guidance policies cycled across workers.",
            "per-arm",
        )

        /** The `lambda` execution setting. */
        val lambda: ExecutionOption<Double> = ExecutionOption(
            "lambda",
            ValueKind.DOUBLE,
            CAT_LOCAL_SEARCH,
            "Penalty weight balancing constraint violation against objective cost.",
            "1.0",
        )

        /** The `arms` execution setting. */
        val arms: ExecutionOption<Int> = ExecutionOption(
            "arms",
            ValueKind.INT,
            CAT_PORTFOLIO,
            "Total portfolio arm pool size (overrides auto-tuning from -p).",
            "max(6, 2 * cores)",
        )

        /** The `ls` execution setting. */
        val localSearchArms: ExecutionOption<Int> = ExecutionOption(
            "ls",
            ValueKind.INT,
            CAT_PORTFOLIO,
            "Number of local-search arms in a mixed portfolio.",
            "auto",
        )

        /** The `bt` execution setting. */
        val backtrackArms: ExecutionOption<Int> = ExecutionOption(
            "bt",
            ValueKind.INT,
            CAT_PORTFOLIO,
            "Number of backtrack arms in a mixed portfolio.",
            "auto",
        )

        /** The `clause-share-lbd` execution setting. */
        val clauseShareLbd: ExecutionOption<Int> = ExecutionOption(
            "clause-share-lbd",
            ValueKind.INT,
            CAT_PORTFOLIO,
            "Maximum LBD of learned clauses exported to the shared portfolio pool.",
            "6",
        )

        /** The `clause-share-len` execution setting. */
        val clauseShareLen: ExecutionOption<Int> = ExecutionOption(
            "clause-share-len",
            ValueKind.INT,
            CAT_PORTFOLIO,
            "Maximum length of learned clauses exported to the shared portfolio pool.",
            "12",
        )

        /** The `slice-work` execution setting. */
        val sliceWork: ExecutionOption<Long> = ExecutionOption(
            "slice-work",
            ValueKind.LONG,
            CAT_PORTFOLIO,
            "Initial single-core portfolio slice work budget.",
            "5000",
        )

        /** The `slice-max-work` execution setting. */
        val sliceMaxWork: ExecutionOption<Long> = ExecutionOption(
            "slice-max-work",
            ValueKind.LONG,
            CAT_PORTFOLIO,
            "Maximum single-core portfolio slice work budget.",
            "150000",
        )

        /** The `slice-growth` execution setting. */
        val sliceGrowth: ExecutionOption<Double> = ExecutionOption(
            "slice-growth",
            ValueKind.DOUBLE,
            CAT_PORTFOLIO,
            "Geometric growth multiplier applied to portfolio slice work.",
            "1.5",
        )

        /** Opt-in single-lane portfolio diagnostic work allowance. */
        val portfolioWork: ExecutionOption<Long> = ExecutionOption(
            "portfolio-work",
            ValueKind.LONG,
            CAT_PORTFOLIO,
            "Single-lane portfolio diagnostic work allowance.",
            "none",
        )

        /** Drive every scheduling and admission decision from charged work instead of elapsed time. */
        val reproducible: ExecutionOption<Boolean> = ExecutionOption(
            "reproducible",
            ValueKind.BOOLEAN,
            CAT_GENERAL,
            "Schedule presolve, portfolio slices, and companions from work instead of time.",
            "false",
        )

        /** Apply automatic bounded root defaults in eligible curated satisfaction pools. Defaults to true. */
        val rootMaintenance: ExecutionOption<Boolean> = ExecutionOption(
            "root-maintenance",
            ValueKind.BOOLEAN,
            CAT_PORTFOLIO,
            "Enable automatic bounded root defaults in curated satisfaction pools.",
            "true",
        )

        /** Optional modeled byte limit per shared learned-clause pool. */
        val sharingMemoryBytes: ExecutionOption<Long> = ExecutionOption(
            "sharing-memory-bytes",
            ValueKind.LONG,
            CAT_PORTFOLIO,
            "Optional modeled byte cap per shared learned-clause pool.",
            "unlimited",
        )

        /** Allow the curated bounded core worker before the first incumbent. Default false. */
        val coreEarly: ExecutionOption<Boolean> = ExecutionOption(
            "core-early",
            ValueKind.BOOLEAN,
            CAT_PORTFOLIO,
            "Run bounded core-guided optimization worker before the first incumbent.",
            "false",
        )

        /** Active companion lifetime in milliseconds, contained by the ordinary solve deadline. */
        val companionActiveMillis: ExecutionOption<Long> = ExecutionOption(
            "companion-active-ms",
            ValueKind.LONG,
            CAT_PORTFOLIO,
            "Active lifetime in ms for portfolio companion workers.",
            "4000",
        )

        internal val companionRepair: ExecutionOption<String> = ExecutionOption(
            "companion-repair",
            ValueKind.STRING,
            CAT_PORTFOLIO,
            "Configure companion repair policy.",
            "fixed",
        )

        /** Stream physical phase and lifecycle progress independently of deterministic work diagnostics. */
        val portfolioProgress: ExecutionOption<Boolean> = ExecutionOption(
            "portfolio-progress",
            ValueKind.BOOLEAN,
            CAT_PORTFOLIO,
            "Emit portfolio phase and lifecycle progress diagnostics.",
            "false",
        )

        /** Select bounded private objective-core refinement. Default [CoreRefinementMode.AUTO]. */
        val coreRefinement: ExecutionOption<CoreRefinementMode> = ExecutionOption(
            "core-refinement",
            ValueKind.CORE_REFINEMENT,
            CAT_PORTFOLIO,
            "Bounded refinement mode for objective-core queries.",
            "auto",
        )

        /** The `phase-retention` execution setting. */
        val phaseRetention: ExecutionOption<Double> = ExecutionOption(
            "phase-retention",
            ValueKind.DOUBLE,
            CAT_PORTFOLIO,
            "Fraction of saved phases retained when reseeding portfolio workers.",
            "0.25",
        )

        /** Select ordinary rewards or opt-in accepted-source and gain-rate rewards. */
        val portfolioReward: ExecutionOption<String> = ExecutionOption(
            "portfolio-reward",
            ValueKind.STRING,
            CAT_PORTFOLIO,
            "Portfolio arm reward policy for adaptive slice scheduling.",
            "ordinary",
        )

        /** Opt-in retained proof coverage share in [0.5, 1] for curated single-core finite optimization. */
        val portfolioProofShare: ExecutionOption<Double> = ExecutionOption(
            "portfolio-proof-share",
            ValueKind.DOUBLE,
            CAT_PORTFOLIO,
            "Proof-coverage share in [0.5, 1] for single-core optimization portfolios.",
            "auto",
        )

        /** Select retained non-restarting workers or all complete sessions for proof coverage. */
        val portfolioProofWorkers: ExecutionOption<String> = ExecutionOption(
            "portfolio-proof-workers",
            ValueKind.STRING,
            CAT_PORTFOLIO,
            "Worker set counted toward portfolio proof coverage.",
            "retained",
        )

        /** Override disjoint task admission; omission permits eligible native first-fail satisfaction queries. */
        val booleanProofTasks: ExecutionOption<Boolean> = ExecutionOption(
            "boolean-proof-tasks",
            ValueKind.BOOLEAN,
            CAT_PORTFOLIO,
            "Enable or disable disjoint Boolean proof tasks in single-core portfolios.",
            "auto",
        )

        /** Select ordinary LP probes or defer them until the other initial probes finish or find an incumbent. */
        val portfolioLpStart: ExecutionOption<String> = ExecutionOption(
            "portfolio-lp-start",
            ValueKind.STRING,
            CAT_PORTFOLIO,
            "Control when LP probes start during initial portfolio probing.",
            "ordinary",
        )

        /** Select initial probe ordering, budgets or measured heuristic admission. */
        val portfolioProbes: ExecutionOption<String> = ExecutionOption(
            "portfolio-probes",
            ValueKind.STRING,
            CAT_PORTFOLIO,
            "Configure initial portfolio probe ordering and budgets.",
            "ordinary",
        )

        internal val portfolioPublications: ExecutionOption<String> = ExecutionOption(
            "portfolio-publications",
            ValueKind.STRING,
            CAT_PORTFOLIO,
            "Configure portfolio incumbent publication policy.",
            "immediate",
        )

        /** The `reseed-stale-threshold` execution setting. */
        val reseedStaleThreshold: ExecutionOption<Int> = ExecutionOption(
            "reseed-stale-threshold",
            ValueKind.INT,
            CAT_PORTFOLIO,
            "Stale slices before reseeding a portfolio worker.",
            "3",
        )

        /** The `ls-residuals` execution setting. */
        val lsResiduals: ExecutionOption<Boolean> = ExecutionOption(
            "ls-residuals",
            ValueKind.BOOLEAN,
            CAT_LOCAL_SEARCH,
            "Include constraint residual diagnostics in local-search statistics.",
            "false",
        )

        /** The `ls-phase-times` execution setting. */
        val lsPhaseTimes: ExecutionOption<Boolean> = ExecutionOption(
            "ls-phase-times",
            ValueKind.BOOLEAN,
            CAT_LOCAL_SEARCH,
            "Include per-phase timing breakdowns in local-search statistics.",
            "false",
        )

        /** The `bt-arm` execution setting. */
        val backtrackArmsByLabel: ExecutionOption<List<String>> = ExecutionOption(
            "bt-arm",
            ValueKind.LABELS,
            CAT_PORTFOLIO,
            "Pin named backtrack arms by catalog label (comma-separated).",
            "auto",
        )

        /** All registered execution options in declaration order. */
        val entries: List<ExecutionOption<*>> get() = byId.values.toList()

        internal val byId by lazy {
            listOf(
                dryRunPresolve, affinePivotOrder, presolvePreserveStructure, presolveStructuralImpact,
                presolveAbortFraction, presolveMaxRounds,
                presolveProbePerVar, presolveProbeTotal,
                nodeLimit, openWorkLimit, sourceLpWorkLimit, sourceLpAllocationLimit, sourceLpOperations, sourceCuts,
                sourcePointCuts, sourceCutBranching, sourceProofLearning, sourceReliabilityBranching,
                sourceAggregateCuts, sourceRootAcceptedBound, sourceFractionalMir, sourceIncumbentCompletion,
                sourceRefutationCenterStep,
                sourceRefutationReuse,
                sourceRefutationPropagation,
                nraWorkLimit, nraDenseCoefficients, nraMatrixCells, niaCandidates, niaMoves,
                maxFlips, maxInstructions, alnsIterations, sharedRestart, openBranching,
                openHintFlips, openHintMinSplits, openLinearIncremental,
                maxDecisions, luby, adaptiveRestart, emaRestart, modeSwitchingRestart,
                phaseSaving, targetPhasing, solutionPhasing, rephaseInterval, maxLearned,
                learnedMemoryBytes, learnedMemoryWork, learnedMemoryScratchBytes,
                lbdGlue, tieredDb, midLbd, vivification, vivifyBatch,
                subsumption, subsumeBatch, inprocessingCadence, rootSimplification, rootSimplifyBatch,
                privateRebuildWork, privateRebuildBytes,
                rootProbeBatch, rootProbeImplications, rootProbeBinaryGate, rootProbeGeneralGate, rootProbeWork,
                inprocessingWork, inprocessingRootWork, inprocessingProbeWork, inprocessingProbeInterval,
                inprocessingSubsumeWork, inprocessingVivifyWork, inprocessingInterval, inprocessingGrowth,
                inprocessingCooldown, inprocessingWarmupWork, lpAutoOffReprobe,
                lpComponentSplit, lpComponentReuse,
                lpAdaptiveWork,
                lpBranching, lpDirectionalGains, lpDirectionalAdvice,
                lpVariableShaving, lpRootCuts, pbLearning, integerRowLearning, integerRowAdmission,
                integerRowReuse, arithmeticLearningWork, arithmeticLearningAllocationBytes,
                propagationAttribution, historicalTableReasons, costAwarePropagation,
                reasonPreflight, pbObjectiveCutoff,
                objectiveGuidedValues, variableSelector, valueSelector, seed, dryRunSolver,
                noise, cb, skewAlpha, initialTemp, coolingRate,
                minTemp, smoothProb, smoothFactor, tabuTenure, sources,
                scoring, acceptance, restart, strategy, localSearchArm, objectiveGuidance,
                lambda, arms, localSearchArms, backtrackArms, clauseShareLbd,
                clauseShareLen, sliceWork, sliceMaxWork, sliceGrowth, portfolioWork, reproducible, coreEarly,
                rootMaintenance, sharingMemoryBytes,
                coreRefinement, companionActiveMillis, companionRepair,
                portfolioProgress,
                phaseRetention, portfolioReward, portfolioProofShare, portfolioProofWorkers, portfolioLpStart,
                booleanProofTasks,
                portfolioProbes, portfolioPublications, reseedStaleThreshold,
                lsResiduals, lsPhaseTimes, backtrackArmsByLabel,
            ).associateBy { it.id }
        }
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
    val explicitArms: Boolean get() = listOf("arms", "ls", "bt").any { it in values }

    internal val privateRebuildBudgetOnly: Boolean
        get() {
            val overrides = values.keys.filter { it in BACKTRACK_OVERRIDE_KEYS }
            return overrides.isNotEmpty() && overrides.all {
                it == "private-rebuild-work" || it == "private-rebuild-bytes" ||
                    it == "learned-memory-scratch-bytes"
            }
        }

    internal fun reader(): ExecutionOptionReader {
        malformed?.let { pipelineConfigError(it) }
        return CapturedExecutionOptionReader(values.toMutableMap())
    }

    internal fun without(vararg keys: String): ExecutionOptions = ExecutionOptions(
        values - keys.toSet(),
        malformed,
        originalPairs.filter { it.substringBefore('=') !in keys },
        numericalCompletion,
    )

    internal fun overriddenBy(other: ExecutionOptions): ExecutionOptions = ExecutionOptions(
        values + other.values,
        other.malformed ?: malformed,
        originalPairs + other.originalPairs,
        numericalCompletion || other.numericalCompletion,
    )

    internal fun validateKnown() {
        val reader = reader()
        for (key in values.keys) {
            val option = ExecutionOption.byId[key] ?: continue
            reader[option]
        }
        reader.finish("source", ExecutionOption.byId.keys.joinToString())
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
    class Invalid(val message: String, val configuration: Boolean) : OptionValue()
}

internal abstract class ExecutionOptionReader {
    abstract operator fun <T> get(option: ExecutionOption<T>): T?
    open fun <T> defaulted(option: ExecutionOption<T>, default: T): T = get(option) ?: default
    abstract fun finish(engine: String, valid: String)
}

private class CapturedExecutionOptionReader(private val values: MutableMap<String, OptionValue>) :
    ExecutionOptionReader() {
    @Suppress("UNCHECKED_CAST")
    override operator fun <T> get(option: ExecutionOption<T>): T? = when (val entry = values.remove(option.id)) {
        null, OptionValue.Automatic -> null

        is OptionValue.Valid -> entry.value as T?

        is OptionValue.Invalid -> if (entry.configuration) {
            pipelineConfigError(entry.message)
        } else {
            throw IllegalArgumentException(entry.message)
        }
    }

    @Suppress("UNCHECKED_CAST")
    override fun <T> defaulted(option: ExecutionOption<T>, default: T): T =
        if (values[option.id] is OptionValue.Valid) get(option) as T else get(option) ?: default

    override fun finish(engine: String, valid: String) {
        if (values.isNotEmpty()) {
            pipelineConfigError("unknown $engine engine param(s) ${values.keys.joinToString()}; valid keys: $valid")
        }
    }
}
