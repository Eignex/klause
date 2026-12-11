package com.eignex.klause.lp.bounding

import com.eignex.klause.lp.cut.NumericalMpsCutSource
import com.eignex.klause.lp.relaxation.LpSourcePreparation

/**
 * Cost tier of an LP-relaxation technique, the LP analogue of [com.eignex.klause.presolve.PresolveTiming].
 * [LpEmphasis] enables a set of tiers as a config-time cost ceiling. The runtime per-node counterpart is
 * [LpEffort]: [MEDIUM] matches `LpEffort.BOUND`, [EXHAUSTIVE] matches `LpEffort.CUTS`, and [FAST] covers
 * the combinatorial checks outside the simplex.
 */
enum class LpTiming {
    /** Cheap, no dense tableau: the combinatorial feasibility / bound checks. */
    FAST,

    /** One per-node dual-simplex solve: the base relaxation bounding + objective propagation. */
    MEDIUM,

    /** Expensive add-ons on top of the simplex: cut separation rounds, the convex-hull column
     *  models, the time-indexed reformulation. */
    EXHAUSTIVE,
}

/**
 * An LP-relaxation technique, the LP analogue of [com.eignex.klause.presolve.PresolvePass]. A technique
 * runs when [LpConfig.resolved] permits it and [LpAutoConfig] finds it structurally applicable. The
 * per-technique overrides isolate one technique; normal solves set only the [LpEmphasis] level.
 *
 * @property id serializable token for the `--lp` spec list and the `klause.lp` property.
 * @property timing the cost tier gating which emphasis levels may run this technique.
 */
enum class LpTechnique(val id: String, val timing: LpTiming) {
    /** Explicit bounded sparse root trial; emphasis levels leave it disabled. */
    SPARSE_TRIAL("sparse-trial", LpTiming.MEDIUM),

    /** Automatic sparse admission policy; emphasis levels leave it disabled. */
    AUTOMATIC_SPARSE("automatic-sparse", LpTiming.MEDIUM),

    /** Cumulative / Disjunctive energetic over-subscription feasibility check. */
    ENERGETIC("energetic", LpTiming.FAST),

    /** Cumulative / Disjunctive preemptive max-flow feasibility bound. */
    CUMULATIVE_FLOW("cumulative-flow", LpTiming.FAST),

    /** Subgradient Lagrangian bound for an AllDifferent. */
    LAGRANGIAN("lagrangian", LpTiming.FAST),

    /** The per-node dual-simplex bounding stack: relaxation bound, objective propagation, Farkas
     *  learning, LP-propagation fixpoint, rounding probe, and the cumulative energetic makespan row. */
    BOUNDING("bounding", LpTiming.MEDIUM),

    /** Structural + Gomory/MIR cut separation rounds and the persistent root pool. */
    CUTS("cuts", LpTiming.EXHAUSTIVE),

    /** Completion-time energy cuts for unary and cumulative scheduling globals, within [CUTS] rounds. */
    SCHEDULING_COMPLETION("scheduling-completion", LpTiming.EXHAUSTIVE),

    /** Circuit / subcircuit arc-model + subtour-elimination cuts. */
    CIRCUIT("circuit", LpTiming.EXHAUSTIVE),

    /** Constant-array Element convex-hull columns. */
    ELEMENT("element", LpTiming.EXHAUSTIVE),

    /** Table convex-hull columns. */
    TABLE("table", LpTiming.EXHAUSTIVE),

    /** NValue one-hot value-hull columns. */
    NVALUE("nvalue", LpTiming.EXHAUSTIVE),

    /** Regular layer-expanded DFA flow-hull columns. */
    REGULAR("regular", LpTiming.EXHAUSTIVE),

    /** Mdd layered flow-hull columns. */
    MDD("mdd", LpTiming.EXHAUSTIVE),

    /** Count-variable GlobalCardinality one-hot count-hull columns. */
    GCC_COUNT("gcc-count", LpTiming.EXHAUSTIVE),

    /** Diffn per-axis cumulative energetic / area makespan rows. */
    DIFFN("diffn", LpTiming.EXHAUSTIVE),

    /** Cumulative / Disjunctive time-indexed `x_{i,t}` reformulation over a bounded horizon. */
    CUMULATIVE_TIME_INDEXED("cumulative-time-indexed", LpTiming.EXHAUSTIVE),

    /**
     * ArrayMinMax big-M tight face on top of the envelope.
     *
     * R. Anderson, J. Huchette, W. Ma, C. Tjandraatmadja and J. P. Vielma, "Strong mixed-integer
     * programming formulations for trained neural networks", Mathematical Programming 183, 2020.
     * https://doi.org/10.1007/s10107-020-01474-5
     */
    LINMAX_TIGHT("linmax-tight", LpTiming.EXHAUSTIVE),

    /**
     * Product `result = a·b` McCormick envelope (square ⇒ secant/tangent).
     *
     * G. P. McCormick, "Computability of global solutions to factorable nonconvex programs: Part I —
     * Convex underestimating problems", Mathematical Programming 10, 1976. https://doi.org/10.1007/BF01580665
     */
    PRODUCT_MCCORMICK("product-mccormick", LpTiming.EXHAUSTIVE),

    /**
     * Boolean RLT: knapsack-row × binary products with McCormick.
     *
     * H. D. Sherali and W. P. Adams, "A hierarchy of relaxations between the continuous and convex hull
     * representations for zero-one programming problems", SIAM J. Discrete Math. 3(3), 1990.
     * https://doi.org/10.1137/0403036
     */
    BOOLEAN_RLT("boolean-rlt", LpTiming.EXHAUSTIVE),

    /** Implied-bound cuts from the probing implication graph; a cut family. */
    IMPLIED_BOUND("implied-bound", LpTiming.EXHAUSTIVE),

    /**
     * Single-node flow-cover cuts from VUB / capacity structure; a cut family.
     *
     * M. W. Padberg, T. J. Van Roy and L. A. Wolsey, "Valid linear inequalities for fixed charge
     * problems", Operations Research 33(4), 1985. https://doi.org/10.1287/opre.33.4.842
     */
    FLOW_COVER("flow-cover", LpTiming.EXHAUSTIVE),
    ;

    /** Token lookup and the id listing for spec parsing / help. */
    companion object {
        /** The technique with serializable [id], or null if none matches. */
        fun fromId(id: String?): LpTechnique? = entries.firstOrNull { it.id == id?.trim()?.lowercase() }

        /** Canonical ids joined for spec/help: `energetic | cumulative-flow | …`. */
        fun ids(): String = entries.joinToString(" | ") { it.id }
    }
}

/**
 * The LP emphasis level, an ordered cost ceiling and the LP analogue of
 * [com.eignex.klause.presolve.PresolveEmphasis]. The portfolio caps arms against the order
 * `OFF < CONSERVATIVE < DEFAULT < AGGRESSIVE`.
 */
enum class LpEmphasis(
    /** Canonical token shown in `--lp` / `--help` and error messages. */
    val id: String,
    /** The [LpTiming] tiers this level permits absent an override. */
    val timings: Set<LpTiming>,
    /** Accepted spellings besides [id]. */
    private val aliases: List<String> = emptyList(),
) {
    /** No LP at all. */
    OFF("off", emptySet(), aliases = listOf("none")),

    /** Cheap combinatorial bounds only (energetic / flow / Lagrangian), no per-node simplex. */
    CONSERVATIVE("conservative", setOf(LpTiming.FAST), aliases = listOf("fast")),

    /** Adds the per-node simplex bounding; no cut rounds or hull models. */
    DEFAULT("default", setOf(LpTiming.FAST, LpTiming.MEDIUM), aliases = listOf("auto")),

    /** Adds the expensive techniques: cuts, hulls, time-indexed. */
    AGGRESSIVE("aggressive", setOf(LpTiming.FAST, LpTiming.MEDIUM, LpTiming.EXHAUSTIVE)),
    ;

    /** Token lookup and the id listing for spec parsing / help. */
    companion object {
        private val byToken: Map<String, LpEmphasis> =
            entries.flatMap { e -> (listOf(e.id) + e.aliases).map { it to e } }.toMap()

        /** `null`/blank/`default`/`auto` → [DEFAULT]; `off`/`none` → [OFF]; `conservative`/`fast` →
         *  [CONSERVATIVE]; `aggressive` → [AGGRESSIVE]; otherwise `null`. */
        fun fromId(id: String?): LpEmphasis? {
            val token = id?.trim()?.lowercase()
            return if (token.isNullOrEmpty()) DEFAULT else byToken[token]
        }

        /** Canonical ids joined for `--help` / error messages: `off | conservative | default | aggressive`. */
        fun ids(): String = entries.joinToString(" | ") { it.id }
    }
}

/**
 * An LP configuration, the LP analogue of [com.eignex.klause.presolve.PresolveConfig]. [resolved] answers
 * whether the config permits a technique; [LpAutoConfig.resolve] adds structural applicability and the
 * dense-tableau size guard.
 *
 * @property emphasis the cost ceiling.
 * @property overrides per-technique force-on/off that wins over the emphasis.
 * @property sourcePreparation source-template policy override, or null to preserve the resolved plan.
 * @property numericalMpsCutSource scoped numerical source cut input when the invocation admits it.
 */
class LpConfig private constructor(
    val emphasis: LpEmphasis,
    val overrides: Map<LpTechnique, Boolean>,
    val sourcePreparation: LpSourcePreparation?,
    internal val numericalMpsCutSource: NumericalMpsCutSource?,
) {
    /** Default LP configuration. */
    constructor() : this(LpEmphasis.DEFAULT, emptyMap(), null)

    constructor(
        emphasis: LpEmphasis = LpEmphasis.DEFAULT,
        overrides: Map<LpTechnique, Boolean> = emptyMap(),
        sourcePreparation: LpSourcePreparation? = null,
    ) : this(emphasis, overrides, sourcePreparation, null)

    internal fun withNumericalMpsCutSource(source: NumericalMpsCutSource): LpConfig =
        LpConfig(emphasis, overrides, sourcePreparation, source)

    /** Whether [technique] is permitted: an explicit override wins, else its tier must be in the emphasis.
     *  Sparse techniques need an override. */
    fun resolved(technique: LpTechnique): Boolean = overrides[technique]
        ?: (technique != LpTechnique.SPARSE_TRIAL && technique != LpTechnique.AUTOMATIC_SPARSE &&
            technique.timing in emphasis.timings)

    internal fun permitsAutomaticSparse(): Boolean = resolved(LpTechnique.AUTOMATIC_SPARSE) &&
        LpTechnique.SPARSE_TRIAL.timing in emphasis.timings && overrides[LpTechnique.SPARSE_TRIAL] != false

    /** This config capped under [ceiling] for a portfolio arm: the lower emphasis, with the ceiling's
     *  overrides and source preparation winning over the arm's own. */
    fun cappedUnder(ceiling: LpConfig): LpConfig {
        val capped = if (emphasis.ordinal <= ceiling.emphasis.ordinal) emphasis else ceiling.emphasis
        return LpConfig(capped, overrides + ceiling.overrides, ceiling.sourcePreparation ?: sourcePreparation,
            ceiling.numericalMpsCutSource ?: numericalMpsCutSource)
    }

    /** Predefined configs and the spec-string [parse]r. */
    companion object {
        /** The library default: [LpEmphasis.DEFAULT] with no overrides. The CLI defaults to [AGGRESSIVE]. */
        val AUTO = LpConfig(LpEmphasis.DEFAULT)

        /** No LP at all. */
        val OFF = LpConfig(LpEmphasis.OFF)

        /** The [LpEmphasis.AGGRESSIVE] ceiling with no overrides. */
        val AGGRESSIVE = LpConfig(LpEmphasis.AGGRESSIVE)

        /**
         * Parse a `--lp` / `klause.lp` spec into an [emphasis] + per-technique [overrides]:
         *  - an emphasis level alone (`default`/`auto`, `off`/`none`, `conservative`/`fast`,
         *    `aggressive`) — e.g. `aggressive`;
         *  - an emphasis level followed by `+<technique>` / `-<technique>` deltas that force individual
         *    techniques on/off on top of it — e.g. `aggressive,-cuts`;
         *  - `all` — every ordinary technique forced on; sparse trials require their explicit option;
         *  - a bare comma-separated technique-id list — each forced on, all others off (force-exactly).
         *
         * `preparation=disabled|object|index|admitted` selects source-template policy independently
         * of these numerical techniques. An unknown or repeated preparation token throws.
         */
        fun parse(spec: String?): LpConfig {
            val tokens = spec?.trim()?.lowercase().orEmpty().split(",").map { it.trim() }
            val preparation = tokens.filter { it.startsWith("preparation=") }
            check(preparation.size <= 1) { "LP preparation policy must be specified once" }
            val mode = preparation.singleOrNull()?.substringAfter("=")?.let { raw ->
                LpSourcePreparation.entries.firstOrNull { it.name.equals(raw, ignoreCase = true) }
                    ?: error("unknown LP preparation policy $raw; expected disabled|object|index|admitted")
            }
            val config = parseTechniques(tokens.filterNot { it.startsWith("preparation=") }.joinToString(","))
            return if (mode == null) config else LpConfig(config.emphasis, config.overrides, mode)
        }

        private fun parseTechniques(spec: String?): LpConfig {
            val s = spec?.trim()?.lowercase().orEmpty()
            if (s.isEmpty()) return AUTO
            if (s == "all") return LpConfig(LpEmphasis.AGGRESSIVE, LpTechnique.entries.associateWith {
                it != LpTechnique.SPARSE_TRIAL && it != LpTechnique.AUTOMATIC_SPARSE
            })
            val tokens = s.split(",").map { it.trim() }.filter { it.isNotEmpty() }
            LpEmphasis.fromId(tokens.first())?.let { base ->
                val overrides = HashMap<LpTechnique, Boolean>()
                for (tok in tokens.drop(1)) {
                    val on = when (tok.firstOrNull()) {
                        '+' -> true
                        '-' -> false
                        else -> error("after an emphasis, `$tok` must be +<technique> or -<technique>")
                    }
                    overrides[techniqueOf(tok.substring(1))] = on
                }
                return LpConfig(base, overrides)
            }
            val on = tokens.map { techniqueOf(it) }.toSet()
            return LpConfig(LpEmphasis.AGGRESSIVE, LpTechnique.entries.associateWith { it in on })
        }

        private fun techniqueOf(id: String): LpTechnique =
            LpTechnique.fromId(id) ?: error("unknown LP technique `$id`; expected ${LpTechnique.ids()}")
    }
}
