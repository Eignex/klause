package com.eignex.klause.lp.bounding

// Every tuning constant of LP bounding that is not a float margin, in one place so that each can be read against the
// others. The float margins are in `LpBoundingMargins.kt`; option defaults are on `LpPlan`.

// Effort ladder. The warmup is shared by LpEffortGovernor; each consumer admits observations under its own conditions.
internal const val LADDER_WARMUP: Int = 64

// `Int.MAX_VALUE` instead makes a demotion irreversible.
internal const val LADDER_REPROBE_BASE: Int = 64

// Node cut separation runs a few extra LP re-solves, so the cut rung must earn more prunes to hold.
internal const val LADDER_CUT_COST_WEIGHT: Int = 3

// Separator gate.
internal const val SEPARATOR_GATE_WARMUP: Int = 64
internal const val SEPARATOR_GATE_WINDOW: Int = 64
internal const val SEPARATOR_GATE_REPROBE_MAX: Int = 8192

// Node query preparation: the per-node allowances a missed preparation must cost before it is delayed, and the longest
// delay.
internal const val MIN_QUERY_PREPARATION_NODES: Int = LADDER_WARMUP / 4
internal const val MAX_QUERY_DELAY: Int = LADDER_WARMUP * LADDER_WARMUP

// Node work budget. The minimum is a floor rather than an off switch: with a persistent basis a stopped solve is
// progress the next node resumes from, and it still bounds.
internal const val MIN_NODE_WORK_OPS: Long = 10_000L

// Keeps a runaway model from spending without limit.
internal const val MAX_NODE_WORK_OPS: Long = 100_000_000L

internal const val INITIAL_NODE_WORK_OPS: Long = 1_000_000L

internal const val SIZE_BUDGET_EXTENT_FACTOR: Long = 64L

internal const val WORK_BUDGET_DEGENERATE_SHARE: Double = 0.3

internal const val WORK_BUDGET_SHRINK_SCALE: Int = 10

// LP work (simplex plus charged node-LP overhead) done in about one millisecond of LP time.
internal const val LP_WORK_PER_MILLI: Long = 20_000L

// Work operations per unit of size for node-LP costs the simplex does not meter. Exact certification runs on
// rationals, hence its weight.
internal object LpNodeOverhead {
    const val BUILD = 4L
    const val SETUP = 2L
    const val EXACT = 32L
    const val FIXING = 2L
    const val EDIT = 1L
    const val GUIDANCE = 1L
}

// Eta-chain length before the gated-residual simplex refactorizes. Its pivots accumulate across nodes, so
// the chain must span many re-solves for the kept factorization to pay; each eta costs one extra sparse
// pass per FTRAN/BTRAN.
internal const val GATED_UPDATE_LIMIT: Int = 400

// Retained root LP.
internal const val SPARSE_LP_MAX_WORK: Long = 150_000_000L
internal const val SPARSE_LP_MAX_FACTOR_ENTRIES: Long = 2_000_000L
internal const val SPARSE_LP_MAX_FACTOR_WORK: Long = 8_000_000L
internal const val SPARSE_LP_CHECKING_ALLOCATION: Long = 16L * 1024L * 1024L
internal const val SPARSE_LP_MAX_PREPARATION_WORK: Long = 8_000_000L
internal const val ROOT_PRIMAL_GUIDANCE_BYTES: Long = 1024L * 1024L
internal const val ROOT_PROGRESS_CHECK_WORK: Long = 16L

// Cut rounds.
internal const val GOMORY_CUTS_PER_ROUND: Int = 8
internal const val CUT_POOL_ROUNDS: Int = 8

// Fewer than the root harvest, since the node solve repeats deeper in the tree.
internal const val SEARCH_CUT_ROUNDS: Int = 4

internal const val MIN_ROW_GENERATION_BATCH: Int = 16

internal const val MAX_PROOF_ROW_BYTES: Long = 64L * 1024 * 1024

// Probe cap for each shaving, redundancy and implied-equality pass.
internal const val SHAVE_MAX_ITERS: Int = 64

// Caps pre-bake OBBT cost (two LP solves per variable); the root bake and harvest cover the rest.
internal const val OBBT_MAX_VARS: Int = 64

// RootRelaxationSize.cost ceiling for per-candidate shave, redundancy and equality probes.
internal const val LP_HARVEST_MAX_RELAXATION_COST: Long = 250_000L

// Component reuse across nodes.
internal const val MIN_COMPONENT_CELLS: Long = 4096L
internal const val MAX_COMPONENT_BYTES: Long = 16L * 1024 * 1024
internal const val MAX_REUSE_COMPONENTS: Int = 1024
internal const val MAX_COMPONENT_PREPARATION_WORK: Long = 16_000_000L
internal const val COMPONENT_LADDER_WINDOW: Int = 16
internal const val COMPONENT_CHECKS_PER_OFFER: Int = 256
internal const val COMPONENT_RESTORATION_WORK_PER_CHECK: Long = 8_000L
internal const val COMPONENT_REFUTATION_MARGIN: Long = 2L

// Component proofs in presolve.
internal const val MIN_PROOF_PARENT_CELLS: Long = 4096L
internal const val MAX_PROOF_COMPONENTS: Int = 64
internal const val MAX_PROOF_DIMENSION: Int = 16
