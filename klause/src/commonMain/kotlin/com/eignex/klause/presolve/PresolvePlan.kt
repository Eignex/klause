package com.eignex.klause.presolve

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
    /** Accepted spellings besides [id]. */
    private val aliases: List<String> = emptyList(),
) {
    /** No presolve. */
    OFF("off", emptySet(), 0, CAPPED_PROBE_BUDGET_PER_VAR, CAPPED_PROBE_TOTAL_BUDGET, aliases = listOf("none")),

    /** Cheap FAST reductions only, applied once. */
    CONSERVATIVE(
        "conservative",
        setOf(PresolveTiming.FAST),
        1,
        CAPPED_PROBE_BUDGET_PER_VAR,
        CAPPED_PROBE_TOTAL_BUDGET,
        aliases = listOf("fast"),
    ),

    /** FAST + MEDIUM reductions, iterated to a fixpoint. */
    DEFAULT(
        "default",
        setOf(PresolveTiming.FAST, PresolveTiming.MEDIUM),
        MAX_PRESOLVE_ROUNDS,
        CAPPED_PROBE_BUDGET_PER_VAR,
        CAPPED_PROBE_TOTAL_BUDGET,
        aliases = listOf("auto"),
    ),

    /** FAST + MEDIUM + EXHAUSTIVE reductions, iterated to a fixpoint. */
    AGGRESSIVE(
        "aggressive",
        setOf(PresolveTiming.FAST, PresolveTiming.MEDIUM, PresolveTiming.EXHAUSTIVE),
        MAX_PRESOLVE_ROUNDS,
        AGGRESSIVE_PROBE_BUDGET_PER_VAR,
        AGGRESSIVE_PROBE_TOTAL_BUDGET,
    ),
    ;

    /** Preset-token lookup. */
    companion object {
        private val byToken: Map<String, PresolveEmphasis> =
            entries.flatMap { e -> (listOf(e.id) + e.aliases).map { it to e } }.toMap()

        /** Parse a preset token, returning [DEFAULT] for no token. */
        fun fromId(id: String?): PresolveEmphasis? {
            val token = id?.trim()?.lowercase()
            return if (token.isNullOrEmpty()) DEFAULT else byToken[token]
        }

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
    /** The pivot order used by affine elimination. */
    val affinePivotOrder: AffinePivotOrder = AffinePivotOrder.MARKOWITZ,
    /** Fractional complexity reduction below which a round ends iteration. */
    val abortFraction: Double = 0.001,
    /** Maximum rounds per source or finite pass schedule. */
    val maxRounds: Int = if (emphasis == PresolveEmphasis.OFF &&
        overrides.any { (pass, enabled) -> enabled && pass.stage == PresolvePass.Stage.PROBLEM }
    ) PresolveEmphasis.DEFAULT.maxRounds else emphasis.maxRounds,
    /** Keep structured readers and binary partitions in affine and structural passes. */
    val preserveStructure: Boolean = false,
    /** Maximum factor/entry visits per rewrite impact observation; zero disables it. */
    val structuralImpactLimit: Int = 0,
) {
    init {
        require(abortFraction.isFinite() && abortFraction in 0.0..1.0)
        require(maxRounds >= 0)
        require(structuralImpactLimit >= 0)
        require(probeBudgetPerVarOverride == null || probeBudgetPerVarOverride >= 0)
        require(probeTotalBudgetOverride == null || probeTotalBudgetOverride >= 0)
    }

    /** Per-variable cap on bake-time SAC `propagate` calls. */
    fun probeBudgetPerVar(): Int = probeBudgetPerVarOverride ?: emphasis.probeBudgetPerVar

    /** Total cap on bake-time SAC `propagate` calls. */
    fun probeTotalBudget(): Int = probeTotalBudgetOverride ?: emphasis.probeTotalBudget

    /** Return this plan with a different affine-elimination pivot order. */
    fun withAffinePivotOrder(pivotOrder: AffinePivotOrder): PresolveConfig =
        PresolveConfig(
            emphasis,
            overrides,
            probeBudgetPerVarOverride,
            probeTotalBudgetOverride,
            pivotOrder,
            abortFraction,
            maxRounds,
            preserveStructure,
            structuralImpactLimit,
        )

    /** Return a request-local effort plan, keeping unspecified limits. */
    fun withEffort(
        abortFraction: Double = this.abortFraction,
        maxRounds: Int = this.maxRounds,
        probeBudgetPerVar: Int? = probeBudgetPerVarOverride,
        probeTotalBudget: Int? = probeTotalBudgetOverride,
        preserveStructure: Boolean = this.preserveStructure,
        structuralImpactLimit: Int = this.structuralImpactLimit,
    ): PresolveConfig = PresolveConfig(
        emphasis, overrides, probeBudgetPerVar, probeTotalBudget, affinePivotOrder, abortFraction, maxRounds,
        preserveStructure, structuralImpactLimit,
    )

    /** Whether [pass] runs under [context]. */
    fun resolved(pass: PresolvePass, context: PresolveContext): Boolean =
        (!context.solutionSetSensitive || pass.guarantees.bijection) && (overrides[pass] ?: auto(pass, context))

    // A comparison over a `{0, 1}` column left reified is carried into the Boolean lane by binary-column
    // substitution, where search branches on it and conflict analysis learns from it; folding it would hold
    // the column in the integer lane. The open lane substitutes no columns, so it always folds.
    internal fun keepsBinaryComparisons(finiteLane: Boolean): Boolean =
        finiteLane && overrides[PresolvePass.FOLD_COMPARISON_CLAUSES] != true

    private fun auto(pass: PresolvePass, context: PresolveContext): Boolean = pass.autoEligible &&
        pass.timing in emphasis.timings &&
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
        // The finite lane probes with [PresolvePass.PROBE] over root domains, and where that pass runs the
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
            PresolveConfig(
                emphasis, overrides + (PresolvePass.BREAK_OBJECTIVE_SYMMETRIES to false),
                probeBudgetPerVarOverride, probeTotalBudgetOverride, affinePivotOrder, abortFraction, maxRounds,
                preserveStructure, structuralImpactLimit,
            )
        }

    /** Disable solution-set-collapsing passes for a pure local-search route. */
    fun forLocalSearch(): PresolveConfig = PresolveConfig(
        emphasis,
        overrides + PresolvePass.entries
            .filter { !it.preservesSolutionSet && it != PresolvePass.ELIMINATE_AFFINE_SINGLETONS }
            .associateWith { false },
        probeBudgetPerVarOverride,
        probeTotalBudgetOverride,
        affinePivotOrder,
        abortFraction,
        maxRounds,
        preserveStructure,
        structuralImpactLimit,
    )

    // Soft clauses read the original literals directly. Keep hard deductions that preserve that coordinate frame.
    internal fun forWeightedClauses(): PresolveConfig = PresolveConfig(
        emphasis,
        overrides + PresolvePass.entries.filter {
            it.stage != PresolvePass.Stage.CONSTRUCTION &&
                it != PresolvePass.PROBE && it != PresolvePass.SUBSUME_CLAUSES
        }.associateWith { false },
        probeBudgetPerVarOverride, probeTotalBudgetOverride, affinePivotOrder, abortFraction, maxRounds,
        preserveStructure, structuralImpactLimit,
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
        fun parse(spec: String?): PresolveConfig {
            val source = spec?.trim()?.lowercase().orEmpty()
            if (source.isEmpty()) return AUTO
            if (source == "all") return PresolveConfig(overrides = PresolvePass.entries.associateWith { true })
            val tokens = source.split(",").map { it.trim() }.filter { it.isNotEmpty() }
            PresolveEmphasis.fromId(tokens.first())?.let { base ->
                val overrides = HashMap<PresolvePass, Boolean>()
                for (token in tokens.drop(1)) {
                    val enabled = when (token.firstOrNull()) {
                        '+' -> true
                        '-' -> false
                        else -> error("after an emphasis, `$token` must be +<pass> or -<pass>")
                    }
                    overrides[passOf(token.substring(1))] = enabled
                }
                return PresolveConfig(base, overrides)
            }
            val enabled = tokens.map { passOf(it) }.toSet()
            return PresolveConfig(overrides = PresolvePass.entries.associateWith { it in enabled })
        }

        private fun passOf(id: String): PresolvePass =
            PresolvePass.fromId(id) ?: error("unknown presolve pass `$id`; expected ${PresolvePass.ids()}")
    }
}
