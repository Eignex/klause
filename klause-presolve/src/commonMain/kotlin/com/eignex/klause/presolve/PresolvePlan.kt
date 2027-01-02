package com.eignex.klause.presolve

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.config.emphasisOf
import com.eignex.klause.config.parseEmphasisSpec

/**
 * Preset effort levels. Each level selects [PresolveTiming] tiers, round count, and [effortScale]
 * multiplier applied to per-pass work limits and the automatic outer safety ceiling.
 */
enum class PresolveEmphasis(
    /** Canonical token shown in `--presolve` / `--help` and error messages (1:1 with the enum name). */
    val id: String,
    /** Cost tiers this level lets run. */
    val timings: Set<PresolveTiming>,
    /** Round-to-fixpoint cap (`0` = no presolve, `1` = a single non-iterating pass). */
    val maxRounds: Int,
    /** Multiplier on per-pass work caps, probe credits, and automatic outer safety ceiling. */
    val effortScale: Double,
    /** Fractional complexity reduction below which a round ends iteration. */
    val abortFraction: Double,
) {
    /** No presolve. */
    OFF(
        "off",
        emptySet(),
        maxRounds = 0,
        effortScale = 0.0,
        abortFraction = 0.001,
    ),

    /** Cheap FAST reductions only, applied once at 0.5x effort. */
    FAST(
        "fast",
        setOf(PresolveTiming.FAST),
        maxRounds = 1,
        effortScale = 0.5,
        abortFraction = 0.01,
    ),

    /** Full active pass suite (FAST + MEDIUM), iterated to a fixpoint at 1.0x effort. */
    DEFAULT(
        "default",
        setOf(PresolveTiming.FAST, PresolveTiming.MEDIUM),
        maxRounds = PresolveTuning.DEFAULT.maxPresolveRounds,
        effortScale = 1.0,
        abortFraction = PresolveTuning.DEFAULT.abortFraction,
    ),

    /** Full active pass suite plus root LP harvest, iterated deeper at 4.0x effort. */
    AGGRESSIVE(
        "aggressive",
        setOf(PresolveTiming.FAST, PresolveTiming.MEDIUM),
        maxRounds = PresolveTuning.DEFAULT.maxPresolveRounds * 2,
        effortScale = 4.0,
        abortFraction = 0.0002,
    ),
    ;

    /** Preset-token lookup. */
    companion object {
        /** Parse a preset token, returning [DEFAULT] for no token. */
        fun fromId(id: String?): PresolveEmphasis? =
            emphasisOf(id, entries, DEFAULT) { level, token -> token == level.id }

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
    // NaN / Int.MIN_VALUE are sentinels for omitted effort limits so explicit values stay distinct from preset/tuning.
    abortFraction: Double = Double.NaN,
    maxRounds: Int = Int.MIN_VALUE,
) {
    private var tuningValue: PresolveTuning = PresolveTuning.DEFAULT
    private var maxRoundsExplicit: Boolean = maxRounds != Int.MIN_VALUE
    private var abortFractionExplicit: Boolean = !abortFraction.isNaN()
    internal var allowAutomaticObjectiveSymmetry: Boolean = true
        private set

    /** Fractional complexity reduction below which a round ends iteration. */
    val abortFraction: Double = if (abortFraction.isNaN()) emphasis.abortFraction else abortFraction

    /** Maximum rounds per source or finite pass schedule. */
    val maxRounds: Int = if (maxRounds == Int.MIN_VALUE) {
        defaultMaxRounds(emphasis, overrides, PresolveTuning.DEFAULT)
    } else {
        maxRounds
    }

    /** Effective effort multiplier; explicit pass overrides on [PresolveEmphasis.OFF] run at 1.0x. */
    val effortScale: Double
        get() = if (emphasis == PresolveEmphasis.OFF && overrides.any { it.value }) 1.0 else emphasis.effortScale

    @InternalKlauseApi
    val tuning: PresolveTuning get() = tuningValue

    init {
        require(this.abortFraction.isFinite() && this.abortFraction in 0.0..1.0)
        require(this.maxRounds >= 0)
    }

    @InternalKlauseApi
    fun withTuning(tuning: PresolveTuning): PresolveConfig {
        if (tuning == tuningValue) return this
        val resolvedMaxRounds = if (maxRoundsExplicit) maxRounds else defaultMaxRounds(emphasis, overrides, tuning)
        val resolvedAbort = when {
            abortFractionExplicit -> abortFraction
            emphasis == PresolveEmphasis.DEFAULT -> tuning.abortFraction
            else -> emphasis.abortFraction
        }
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
    ): PresolveConfig = copyWith(
        abortFraction = abortFraction,
        abortFractionExplicit = abortFractionExplicit || abortFraction != this.abortFraction,
        maxRounds = if (maxRounds == Int.MIN_VALUE) this.maxRounds else maxRounds,
        maxRoundsExplicit = maxRoundsExplicit || maxRounds != Int.MIN_VALUE,
    )

    private fun copyWith(
        overrides: Map<PresolvePass, Boolean> = this.overrides,
        abortFraction: Double = this.abortFraction,
        abortFractionExplicit: Boolean = this.abortFractionExplicit,
        maxRounds: Int = this.maxRounds,
        maxRoundsExplicit: Boolean = this.maxRoundsExplicit,
        tuning: PresolveTuning = this.tuningValue,
        allowAutomaticObjectiveSymmetry: Boolean = this.allowAutomaticObjectiveSymmetry,
    ): PresolveConfig = PresolveConfig(
        emphasis,
        overrides,
        abortFraction,
        maxRounds,
    ).also {
        it.tuningValue = tuning
        it.maxRoundsExplicit = maxRoundsExplicit
        it.abortFractionExplicit = abortFractionExplicit
        it.allowAutomaticObjectiveSymmetry = allowAutomaticObjectiveSymmetry
    }

    /** Whether [pass] runs under [context]. */
    fun resolved(pass: PresolvePass, context: PresolveContext): Boolean =
        (!context.solutionSetSensitive || pass.guarantees.bijection) &&
            (!context.solutionCoverage || pass.guaranteesUnder(context).coversSource) &&
            (overrides[pass] ?: auto(pass, context))

    // A comparison over a `{0, 1}` column left reified is carried into the Boolean lane by binary-column
    // substitution, where search branches on it and conflict analysis learns from it; folding it would hold
    // the column in the integer lane. The open lane substitutes no columns, so it always folds.
    @InternalKlauseApi
    fun keepsBinaryComparisons(finiteLane: Boolean): Boolean =
        finiteLane && overrides[PresolvePass.FOLD_COMPARISON_CLAUSES] != true

    // Objective symmetry permutes objective-bearing columns with matching weights; incomplete heuristic routes
    // suppress it unless the user explicitly requested `+symmetry`.
    @InternalKlauseApi
    fun usesObjectiveSymmetry(context: PresolveContext): Boolean =
        context.linearObjective != null &&
            (overrides[PresolvePass.BREAK_SYMMETRIES] == true || allowAutomaticObjectiveSymmetry)

    private fun auto(pass: PresolvePass, context: PresolveContext): Boolean {
        if (pass == PresolvePass.LP_HARVEST) return emphasis == PresolveEmphasis.AGGRESSIVE
        if (pass.timing !in emphasis.timings) return false
        if (!pass.guarantees.bijection && context.solutionSetSensitive) return false
        if (pass == PresolvePass.BREAK_SYMMETRIES && context.modelBreaksSymmetry) return false
        if (pass == PresolvePass.PROBE_INT &&
            emphasis != PresolveEmphasis.AGGRESSIVE &&
            context.linearObjective != null
        ) {
            return false
        }
        return true
    }

    /** Problem-transform passes enabled for [context], in priority order. */
    fun problemPasses(context: PresolveContext): List<PresolvePass> =
        problemPasses(context, PresolvePass.Capability.FINITE)

    @InternalKlauseApi
    fun problemPasses(context: PresolveContext, capability: PresolvePass.Capability): List<PresolvePass> =
        PresolvePass.entries.filter {
            it.stage == PresolvePass.Stage.PROBLEM &&
                capability.supports(it.capability) &&
                resolved(it, context)
        }

    // Ordering interchangeable objective columns leaves a heuristic walk fewer feasible points, so incomplete
    // routes protect objective columns unless `+symmetry` was requested explicitly.
    @InternalKlauseApi
    fun withoutAutomaticObjectiveSymmetry(): PresolveConfig =
        if (overrides[PresolvePass.BREAK_SYMMETRIES] == true || !allowAutomaticObjectiveSymmetry) {
            this
        } else {
            copyWith(allowAutomaticObjectiveSymmetry = false)
        }

    /** Disable solution-set-collapsing passes for a pure local-search route. */
    fun forLocalSearch(): PresolveConfig = copyWith(
        overrides = overrides + PresolvePass.entries
            .filter { !it.preservesSolutionSet && it != PresolvePass.ELIMINATE_AFFINE_SINGLETONS }
            .associateWith { false },
    )

    // Soft clauses remap through proven hard pins and signed equivalences. Keep only passes that
    // preserve every hard-feasible assignment or replace variables by exact literal equivalences.
    @InternalKlauseApi
    fun forWeightedClauses(): PresolveConfig = copyWith(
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
        val DEFAULT = PresolveConfig(PresolveEmphasis.DEFAULT)

        /** A plan with all presolve disabled. */
        val OFF = PresolveConfig(PresolveEmphasis.OFF)

        /** Parse an effort level plus optional `+pass` / `-pass` overrides. */
        fun parse(spec: String?): PresolveConfig = parseEmphasisSpec(
            spec, { PresolveEmphasis.fromId(it) }, PresolveEmphasis.DEFAULT, PresolvePass.entries, "pass",
        ) { id ->
            PresolvePass.fromId(id) ?: error("unknown presolve pass `$id`; expected ${PresolvePass.ids()}")
        }?.let { (emphasis, overrides) -> PresolveConfig(emphasis, overrides) } ?: DEFAULT

        private fun defaultMaxRounds(
            emphasis: PresolveEmphasis,
            overrides: Map<PresolvePass, Boolean>,
            tuning: PresolveTuning,
        ): Int = when (emphasis) {
            PresolveEmphasis.OFF -> if (
                overrides.any { (pass, enabled) -> enabled && pass.stage == PresolvePass.Stage.PROBLEM }
            ) tuning.maxPresolveRounds else 0
            PresolveEmphasis.FAST -> 1
            PresolveEmphasis.DEFAULT -> tuning.maxPresolveRounds
            PresolveEmphasis.AGGRESSIVE -> tuning.maxPresolveRounds * 2
        }
    }
}
