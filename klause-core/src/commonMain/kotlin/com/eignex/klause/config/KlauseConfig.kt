package com.eignex.klause.config

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.ir.DomainStorageSettings
import com.eignex.klause.ir.ProblemSettings

/** Default lower bound for an unbounded `var int`: the full `Long` floor, so no artificial clamp clips a
 *  legitimate value. Span and coefficient arithmetic on domain bounds must stay overflow-safe. */
const val DEFAULT_UNBOUNDED_INT_LO: Long = Long.MIN_VALUE

/** Default upper bound for unbounded `var int`; counterpart to [DEFAULT_UNBOUNDED_INT_LO]. */
const val DEFAULT_UNBOUNDED_INT_HI: Long = Long.MAX_VALUE

/** MiniZinc's default range for an unbounded `var int` (`±10^6`). This is a semantic default, so an
 *  `unsat` within it is a sound `unsat`. */
const val MINIZINC_UNBOUNDED_DEFAULT: Long = 1_000_000

/** Default integer-domain span above which LP feasibility and bound tightening run ahead of the root
 *  bake, whose bound propagation would otherwise grind O(span). A pure cost gate. */
const val DEFAULT_LARGE_SPAN_THRESHOLD: Long = 1_000_000

/** Default relaxation-size cap (`rows × (cols + rows + 1)` cells) for optional global-constraint
 *  hulls, a pure per-node cost guard. Linear rows are always admitted regardless of this cap. */
const val DEFAULT_LP_MAX_TABLEAU_CELLS: Long = 1L shl 20

/** Default span threshold (inclusive) below which a non-contiguous int domain is stored as a bitset
 *  (at most 64 longs) rather than a run or survivor list. A pure storage/speed tradeoff. */
const val DEFAULT_BITSET_THRESHOLD: Int = 4096

/**
 * Maximum present-value count for a propagator's value-by-value walk. Larger domains use
 * span-independent bounds, cover or position reasoning. Matches [DEFAULT_BITSET_THRESHOLD]
 * so bitset-sized domains remain cheap to iterate; above the cap pruning may be weaker
 * but remains sound.
 */
const val DEFAULT_DOMAIN_WALK_CAP: Long = DEFAULT_BITSET_THRESHOLD.toLong()

/**
 * Immutable invocation configuration: storage policy and preparation effort for one invocation.
 * Source interpretation belongs to [com.eignex.klause.ir.SemanticOverrides].
 *
 * Two usage modes:
 *  - **Ambient:** set [current] once at startup (e.g. a CLI entry point translating env vars
 *    via [fromProps]) and let APIs that don't take an explicit config capture it at entry.
 *  - **Explicit:** pass a [KlauseConfig] straight to `Compiler` or
 *    `VariableSchema.compile(config)` when you need per-call control (tests, embedding).
 *    Source models retain [problemSettings] through preparation and solving.
 *
 * Reading env vars and system properties is the responsibility of platform entry points, which feed a
 * [fromProps] lookup. Presolve has no env key: it is set programmatically or via the CLI `--presolve` flag.
 */
data class KlauseConfig(
    /** Integer-domain span above which LP preparation runs ahead of the root bake (see
     *  [DEFAULT_LARGE_SPAN_THRESHOLD]). Wide columns coupled to continuous columns also use it. */
    val largeSpanThreshold: Long = DEFAULT_LARGE_SPAN_THRESHOLD,

    /** Relaxation-size cap for optional global-constraint hulls (see [DEFAULT_LP_MAX_TABLEAU_CELLS]). */
    val lpMaxTableauCells: Long = DEFAULT_LP_MAX_TABLEAU_CELLS,

    /** Bitset storage span threshold (see [DEFAULT_BITSET_THRESHOLD]). */
    val bitsetThreshold: Int = DEFAULT_BITSET_THRESHOLD,
) {
    /** Narrow immutable resource settings for source models and their projections. */
    fun problemSettings(): ProblemSettings = ProblemSettings(
        storage = DomainStorageSettings(bitsetThreshold),
        largeSpanThreshold = largeSpanThreshold,
        lpMaxTableauCells = lpMaxTableauCells,
    )

    /** Default configuration values. */
    companion object {
        /** Built-in defaults. */
        val DEFAULT: KlauseConfig = KlauseConfig()

        /**
         * Ambient configuration consulted by APIs that don't take an explicit [KlauseConfig]
         * (notably `VariableSchema.compile()` and format entry points). Assign once at application
         * startup, before compiling. Defaults to [DEFAULT].
         */
        var current: KlauseConfig = DEFAULT

        @InternalKlauseApi
        val propertyKeys: List<String> = listOf(
            LARGE_SPAN_THRESHOLD_KEY,
            LP_MAX_TABLEAU_CELLS_KEY,
            BITSET_THRESHOLD_KEY,
        )

        /**
         * Layer property/env/file overrides onto [base], reading each knob of `KlauseConfigSchema` through
         * [lookup], which maps a property key such as `klause.bitset.threshold` to its raw value or
         * `null`. Unset or unparseable values leave [base] untouched. Source-semantic keys are rejected; pass
         * [com.eignex.klause.ir.SemanticOverrides] to the source entry.
         */
        fun fromProps(base: KlauseConfig = current, lookup: (String) -> String?): KlauseConfig {
            for (key in retiredSourceKeys) {
                require(lookup(key) == null) { "$key is source semantics; pass SemanticOverrides at the source entry" }
            }
            var config = base
            lookup(LARGE_SPAN_THRESHOLD_KEY)?.trim()?.toLongOrNull()?.let {
                config = config.copy(largeSpanThreshold = it)
            }
            lookup(LP_MAX_TABLEAU_CELLS_KEY)?.trim()?.toLongOrNull()?.let {
                config = config.copy(lpMaxTableauCells = it)
            }
            lookup(BITSET_THRESHOLD_KEY)?.trim()?.toIntOrNull()?.let {
                config = config.copy(bitsetThreshold = it)
            }
            return config
        }

        private const val LARGE_SPAN_THRESHOLD_KEY = "klause.large.span.threshold"
        private const val LP_MAX_TABLEAU_CELLS_KEY = "klause.lp.max.tableau.cells"
        private const val BITSET_THRESHOLD_KEY = "klause.bitset.threshold"

        private val retiredSourceKeys = listOf(
            "klause.pin.absent.opt.vars",
            "klause.unbounded.int.lo",
            "klause.unbounded.int.hi",
            "klause.float.buckets",
            "klause.float.scale",
            "klause.unbounded.float.lo",
            "klause.unbounded.float.hi",
        )
    }
}
