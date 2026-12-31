package com.eignex.klause.presolve

import com.eignex.klause.config.emphasisOf
import com.eignex.klause.config.parseEmphasisSpec
import com.eignex.klause.ir.Problem
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.concurrent.ExecutionScope
import com.eignex.util.concurrent.executionScope

// Public preset defaults for bake-time SAC `propagate` call caps on PresolveEmphasis; pipeline execution
// additionally bounds integer SAC work through a PresolveBudget slice.
private const val STANDARD_PROBE_BUDGET_PER_VAR = 256
private const val STANDARD_PROBE_TOTAL_BUDGET = 20_000
private const val AGGRESSIVE_PROBE_BUDGET_PER_VAR = 4_096
private const val AGGRESSIVE_PROBE_TOTAL_BUDGET = 250_000
private const val PARALLEL_PRESOLVE_MIN_SIZE = 4_096L

/**
 * Preset effort levels. Each level is a bundle of enabled [PresolveTiming] tiers and a
 * round-to-fixpoint cap. Per-pass overrides on [PresolveConfig] sit on top of the level.
 */
enum class PresolveEmphasis(
    /** Canonical token shown in `--presolve` / `--help` and error messages. */
    val id: String,
    /** Cost tiers this level lets run. */
    val timings: Set<PresolveTiming>,
    /** Round-to-fixpoint cap (`0` = no presolve, `1` = a single non-iterating pass). */
    val maxRounds: Int,
    /** Per-var cap on bake-time SAC `propagate` calls. */
    val probeBudgetPerVar: Int,
    /** Total cap on bake-time SAC `propagate` calls across all variables. */
    val probeTotalBudget: Int,
    // Accepted spellings besides `id`.
    private val aliases: List<String> = emptyList(),
) {
    /** No presolve. */
    OFF(
        "off",
        emptySet(),
        0,
        STANDARD_PROBE_BUDGET_PER_VAR,
        STANDARD_PROBE_TOTAL_BUDGET,
        aliases = listOf("none"),
    ),

    /** Cheap FAST reductions only, applied once. */
    CONSERVATIVE(
        "conservative",
        setOf(PresolveTiming.FAST),
        1,
        STANDARD_PROBE_BUDGET_PER_VAR,
        STANDARD_PROBE_TOTAL_BUDGET,
        aliases = listOf("fast"),
    ),

    /** FAST + MEDIUM reductions, iterated to a fixpoint. */
    DEFAULT(
        "default",
        setOf(PresolveTiming.FAST, PresolveTiming.MEDIUM),
        PresolveTuning.DEFAULT.maxPresolveRounds,
        STANDARD_PROBE_BUDGET_PER_VAR,
        STANDARD_PROBE_TOTAL_BUDGET,
        aliases = listOf("auto"),
    ),

    /** FAST + MEDIUM + EXHAUSTIVE reductions, iterated to a fixpoint. */
    AGGRESSIVE(
        "aggressive",
        setOf(PresolveTiming.FAST, PresolveTiming.MEDIUM, PresolveTiming.EXHAUSTIVE),
        PresolveTuning.DEFAULT.maxPresolveRounds,
        AGGRESSIVE_PROBE_BUDGET_PER_VAR,
        AGGRESSIVE_PROBE_TOTAL_BUDGET,
    ),
    ;

    /** Preset-token lookup. */
    companion object {
        /** Parse a preset token, returning [DEFAULT] for no token. */
        fun fromId(id: String?): PresolveEmphasis? =
            emphasisOf(id, entries, DEFAULT) { level, token -> token == level.id || token in level.aliases }

        /** Canonical preset ids, joined for command-line help and errors. */
        fun ids(): String = entries.joinToString(" | ") { it.id }
    }
}

/**
 * Selects presolve work independently from the round engine. It combines an effort [emphasis]
 * with explicit per-pass [overrides].
 */
class PresolveConfig(
    val emphasis: PresolveEmphasis = PresolveEmphasis.DEFAULT,
    val overrides: Map<PresolvePass, Boolean> = emptyMap(),
    private val probeBudgetPerVarOverride: Int? = null,
    private val probeTotalBudgetOverride: Int? = null,
    /** Fractional complexity reduction below which a round ends iteration. */
    val abortFraction: Double = 0.001,
    // Int.MIN_VALUE is an internal sentinel for an omitted round limit so explicit defaults stay distinct from tuning.
    maxRounds: Int = Int.MIN_VALUE,
) {
    private var tuningValue: PresolveTuning = PresolveTuning.DEFAULT
    private var maxRoundsExplicit: Boolean = maxRounds != Int.MIN_VALUE
    private var abortFractionExplicit: Boolean = abortFraction != PresolveTuning.DEFAULT.abortFraction

    /** Maximum rounds per source or finite pass schedule. */
    val maxRounds: Int = if (maxRounds == Int.MIN_VALUE) {
        defaultMaxRounds(emphasis, overrides, PresolveTuning.DEFAULT)
    } else {
        maxRounds
    }

    internal val tuning: PresolveTuning get() = tuningValue

    init {
        require(abortFraction.isFinite() && abortFraction in 0.0..1.0)
        require(this.maxRounds >= 0)
        require(probeBudgetPerVarOverride == null || probeBudgetPerVarOverride >= 0)
        require(probeTotalBudgetOverride == null || probeTotalBudgetOverride >= 0)
    }

    /** Per-variable cap on bake-time SAC `propagate` calls. */
    fun probeBudgetPerVar(): Int =
        probeBudgetPerVarOverride ?: tuningValue.probeBudgetPerVar ?: emphasis.probeBudgetPerVar

    /** Total cap on bake-time SAC `propagate` calls. */
    fun probeTotalBudget(): Int =
        probeTotalBudgetOverride ?: tuningValue.probeTotalBudget ?: emphasis.probeTotalBudget

    internal var passLanes = 1
        private set
    internal var passScope: ExecutionScope? = null
        private set
    private var rootProbesOnly = false
    internal val matrixScope: ExecutionScope? get() = if (rootProbesOnly) null else passScope

    // On small models a few cheap scans cannot pay for snapshots and concurrent publication.
    // This limits only preparation. The search portfolio still owns the full solve scope.
    internal fun withSolveLanes(problem: Problem, cores: Int, scope: ExecutionScope? = passScope): PresolveConfig {
        val size = problem.numFactors.toLong() + problem.numBoolVars + problem.numIntVars + problem.numRealVars
        if (cores <= 1) return withPassLanes(1, null)
        val small = size < PARALLEL_PRESOLVE_MIN_SIZE
        // Even a small model can spend its entire budget probing bounds before reaching holes.
        // These tiers use the same baked root and do not need private matrix snapshots.
        if (small && (problem.numIntVars == 0 || !BakeConfig.from(this).probeIntHoles)) {
            return withPassLanes(1, null)
        }
        return withPassLanes(cores, scope).also { it.rootProbesOnly = small }
    }

    internal fun withPassLanes(cores: Int, scope: ExecutionScope? = passScope): PresolveConfig =
        if (cores <= 1 && passLanes == 1) this else copyWith().also {
            it.passLanes = minOf(cores, scope?.parallelism ?: cores)
            it.passScope = scope.takeIf { it != null && cores > 1 }
        }

    internal fun <T> withPassScope(stop: ExecutionControl, budget: PresolveBudget?, body: (PresolveConfig) -> T): T {
        if (passScope != null || passLanes < 2 || budget == null || stop.workScheduled ||
            (maxRounds == 0 && !BakeConfig.from(this).anyEnabled)
        ) {
            return body(this)
        }
        return executionScope(passLanes) { body(withPassLanes(passLanes, it)) }
    }

    internal fun withTuning(tuning: PresolveTuning): PresolveConfig {
        if (tuning == tuningValue) return this
        val resolvedMaxRounds = if (maxRoundsExplicit) maxRounds else defaultMaxRounds(emphasis, overrides, tuning)
        val resolvedAbort = if (abortFractionExplicit) abortFraction else tuning.abortFraction
        return copyWith(
            abortFraction = resolvedAbort,
            abortFractionExplicit = abortFractionExplicit,
            maxRounds = resolvedMaxRounds,
            maxRoundsExplicit = maxRoundsExplicit,
            tuning = tuning,
        )
    }

    /** Return a request-local effort plan, keeping unspecified limits. */
    fun withEffort(
        abortFraction: Double = this.abortFraction,
        maxRounds: Int = Int.MIN_VALUE,
        probeBudgetPerVar: Int? = probeBudgetPerVarOverride,
        probeTotalBudget: Int? = probeTotalBudgetOverride,
    ): PresolveConfig = copyWith(
        probeBudgetPerVarOverride = probeBudgetPerVar,
        probeTotalBudgetOverride = probeTotalBudget,
        abortFraction = abortFraction,
        abortFractionExplicit = abortFractionExplicit || abortFraction != this.abortFraction,
        maxRounds = if (maxRounds == Int.MIN_VALUE) this.maxRounds else maxRounds,
        maxRoundsExplicit = maxRoundsExplicit || maxRounds != Int.MIN_VALUE,
    )

    private fun copyWith(
        overrides: Map<PresolvePass, Boolean> = this.overrides,
        probeBudgetPerVarOverride: Int? = this.probeBudgetPerVarOverride,
        probeTotalBudgetOverride: Int? = this.probeTotalBudgetOverride,
        abortFraction: Double = this.abortFraction,
        abortFractionExplicit: Boolean = this.abortFractionExplicit,
        maxRounds: Int = this.maxRounds,
        maxRoundsExplicit: Boolean = this.maxRoundsExplicit,
        tuning: PresolveTuning = this.tuningValue,
    ): PresolveConfig = PresolveConfig(
        emphasis,
        overrides,
        probeBudgetPerVarOverride,
        probeTotalBudgetOverride,
        abortFraction,
        maxRounds,
    ).also {
        it.passLanes = passLanes
        it.passScope = passScope
        it.rootProbesOnly = rootProbesOnly
        it.tuningValue = tuning
        it.maxRoundsExplicit = maxRoundsExplicit
        it.abortFractionExplicit = abortFractionExplicit
    }

    /** Whether [pass] runs under [context]. */
    fun resolved(pass: PresolvePass, context: PresolveContext): Boolean =
        (!context.solutionSetSensitive || pass.guarantees.bijection) &&
            (!context.solutionCoverage || pass.guaranteesUnder(context).coversSource) &&
            (overrides[pass] ?: auto(pass, context))

    // A comparison over a `{0, 1}` column left reified is carried into the Boolean lane by binary-column
    // substitution, where search branches on it and conflict analysis learns from it; folding it would hold
    // the column in the integer lane. The open lane substitutes no columns, so it always folds.
    internal fun keepsBinaryComparisons(finiteLane: Boolean): Boolean =
        finiteLane && overrides[PresolvePass.FOLD_COMPARISON_CLAUSES] != true

    private fun auto(pass: PresolvePass, context: PresolveContext): Boolean = pass.timing in emphasis.timings &&
        (pass.guarantees.bijection || !context.solutionSetSensitive) &&
        !((pass == PresolvePass.BREAK_SYMMETRIES || pass == PresolvePass.BREAK_OBJECTIVE_SYMMETRIES) &&
            context.modelBreaksSymmetry) &&
        (pass != PresolvePass.BREAK_OBJECTIVE_SYMMETRIES || context.linearObjective != null)

    /** Problem-transform passes enabled for [context], in priority order. */
    fun problemPasses(context: PresolveContext): List<PresolvePass> =
        problemPasses(context, PresolvePass.Capability.FINITE)

    internal fun problemPasses(context: PresolveContext, capability: PresolvePass.Capability): List<PresolvePass> {
        val passes = PresolvePass.entries.filter {
            it.stage == PresolvePass.Stage.PROBLEM &&
                capability.supports(it.capability) &&
                resolved(it, context)
        }
        // The finite lane probes with `PresolvePass.PROBE` over root domains, and where that pass runs the
        // open-range form would repeat its source half.
        val probesElsewhere = capability == PresolvePass.Capability.FINITE || PresolvePass.PROBE in passes
        val scheduled = if (probesElsewhere) passes - PresolvePass.PROBE_OPEN_RANGES else passes
        // The objective pass includes protection-only fallback and value symmetry; a second scan would
        // repeat the same preparation when the first found no generator.
        return if (PresolvePass.BREAK_OBJECTIVE_SYMMETRIES in scheduled) {
            scheduled - PresolvePass.BREAK_SYMMETRIES
        } else {
            scheduled
        }
    }

    // Ordering interchangeable columns leaves a heuristic walk fewer feasible points, so incomplete routes run
    // the pass only on an explicit request.
    internal fun withoutAutomaticObjectiveSymmetry(): PresolveConfig =
        if (overrides[PresolvePass.BREAK_OBJECTIVE_SYMMETRIES] == true) {
            this
        } else {
            copyWith(overrides = overrides + (PresolvePass.BREAK_OBJECTIVE_SYMMETRIES to false))
        }

    /** Disable solution-set-collapsing passes for a pure local-search route. */
    fun forLocalSearch(): PresolveConfig = copyWith(
        overrides = overrides + PresolvePass.entries
            .filter { !it.preservesSolutionSet && it != PresolvePass.ELIMINATE_AFFINE_SINGLETONS }
            .associateWith { false },
    )

    // Soft clauses remap through proven hard pins and signed equivalences. Keep only passes that
    // preserve every hard-feasible assignment or replace variables by exact literal equivalences.
    internal fun forWeightedClauses(): PresolveConfig = copyWith(
        overrides = overrides + PresolvePass.entries.filter {
            it.stage != PresolvePass.Stage.CONSTRUCTION &&
                it != PresolvePass.REMOVE_REDUNDANT &&
                it != PresolvePass.PROBE &&
                it != PresolvePass.IMPLICATION_GRAPH &&
                it != PresolvePass.SUBSUME_CLAUSES
        }.associateWith { false },
    )

    /** Predefined plans and parser. */
    companion object {
        /** The shipped default plan. */
        val AUTO = PresolveConfig(PresolveEmphasis.DEFAULT)

        /** Alias for [AUTO]. */
        val DEFAULT = AUTO

        /** A plan with all presolve disabled. */
        val NONE = PresolveConfig(PresolveEmphasis.OFF)

        /** Parse an effort level plus optional `+pass` / `-pass` overrides. */
        fun parse(spec: String?): PresolveConfig = parseEmphasisSpec(
            spec, { PresolveEmphasis.fromId(it) }, PresolveEmphasis.DEFAULT, PresolvePass.entries, "pass",
        ) { id ->
            PresolvePass.fromId(id) ?: error("unknown presolve pass `$id`; expected ${PresolvePass.ids()}")
        }?.let { (emphasis, overrides) -> PresolveConfig(emphasis, overrides) } ?: AUTO

        private fun defaultMaxRounds(
            emphasis: PresolveEmphasis,
            overrides: Map<PresolvePass, Boolean>,
            tuning: PresolveTuning,
        ): Int = when (emphasis) {
            PresolveEmphasis.OFF -> if (
                overrides.any { (pass, enabled) -> enabled && pass.stage == PresolvePass.Stage.PROBLEM }
            ) tuning.maxPresolveRounds else 0
            PresolveEmphasis.CONSERVATIVE -> 1
            PresolveEmphasis.DEFAULT, PresolveEmphasis.AGGRESSIVE -> tuning.maxPresolveRounds
        }
    }
}
