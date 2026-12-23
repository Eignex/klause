package com.eignex.klause.solver.pipeline

import com.eignex.util.numbers.BigFraction
import kotlin.time.Duration
import kotlin.time.Duration.Companion.milliseconds

// Every tuning constant of the solve pipeline that is not a float margin, in one place so that each can be read
// against the others. The float margins are in `PipelineMargins.kt`.

// Open portfolio.
internal const val OPEN_LS_ARMS: Int = 3

// The descent's least share of an optimizing run: half, the rest to local search.
internal const val OPEN_DESCENT_SHARE: Double = 0.5

// The theory's least share of a satisfaction run, the rest to local search: only the theory can refute.
internal const val OPEN_THEORY_SHARE: Double = 0.75

// Wall-clock ceiling on the seed LP, a small slice beside any portfolio budget.
internal val OPEN_SEED_BUDGET: Duration = 500.milliseconds

internal const val REAL_LINEAR_RESTART_DECISIONS: Long = 768L

// Models on which the default portfolio may start with weighted cores.
internal const val WEIGHTED_CORE_COLUMNS: Int = 16_384
internal const val WEIGHTED_CORE_FACTORS: Int = 16_384
internal const val WEIGHTED_CORE_ENTRIES: Long = 2_000_000L

// Independent components: the most groups whose outcomes are kept individually, and the slices the components take
// turns in, which grow from the initial size to the maximum.
internal const val MAX_INDIVIDUAL_OUTCOMES: Int = 64
internal const val COMPONENT_INITIAL_SLICE_NODES: Long = 64L
internal const val COMPONENT_MIN_WORK_SLICE_NODES: Long = 512L
internal const val COMPONENT_MAX_SLICE_NODES: Long = 150_000L
internal const val COMPONENT_INITIAL_SLICE_MS: Long = 250L
internal const val COMPONENT_MAX_SLICE_MS: Long = 5_000L
internal const val COMPONENT_MIN_DEADLINE_SLICE_MS: Long = 50L

// Companion searches: the work of one slice, and the work granted per millisecond.
internal const val COMPANION_SLICE_WORK: Long = 5_000L
internal const val COMPANION_WORK_PER_MS: Long = 5L

// Neighborhood selection of joint repair, and the refutations that guide it.
internal const val REPAIR_MAX_FREE_INTEGERS: Int = 32
internal const val REPAIR_MAX_SELECTION_VISITS: Int = 8192
internal const val REPAIR_MAX_INDEX_ENTRIES: Int = 1_048_576
internal const val REPAIR_MAX_GUIDANCE_SCALAR_BITS: Int = 4096
internal const val REPAIR_MAX_REFUTED_PINS: Int = 4
internal const val REPAIR_MAX_REFUTATION_BOOLEANS: Int = 4096
internal const val REPAIR_GUIDANCE_MAX_COLUMNS: Int = 4096

// Exact joint repair: the slice of one query, and the refuted neighborhoods it remembers.
internal const val REPAIR_QUERY_SLICE_MILLIS: Long = 10L
internal const val REPAIR_QUERY_SLICE_WORK: Long = 64L
internal const val REPAIR_MAX_REFUTED_CONDITIONS: Int = 4
internal const val REPAIR_MAX_REFUTATION_ENTRIES: Int = 4096
internal const val REPAIR_MAX_REFUTATION_SCALAR_BITS: Int = 4096
internal const val REPAIR_MAX_REFUTATION_BYTES: Long = 1_048_576L

// Numerical joint repair. A dive may take a node per integer and Boolean plus the slack, within the
// minimum and maximum.
internal const val REPAIR_DIVE_MIN_NODES: Int = 256
internal const val REPAIR_DIVE_MAX_NODES: Int = 1024
internal const val REPAIR_DIVE_NODE_SLACK: Int = 64
internal const val REPAIR_DIVE_MAX_BACKTRACKS: Int = 16
internal const val REPAIR_MAX_STALLED_CAPTURES: Int = 4

// Diagnostic record of joint repair.
internal const val REPAIR_OBSERVATION_MAX_RECORDS: Int = 64
internal const val REPAIR_OBSERVATION_MAX_ENTRIES: Int = 16_384
internal const val REPAIR_OBSERVATION_MAX_BYTES: Long = 1_048_576L
internal const val REPAIR_OBSERVATION_MAX_SCALAR_BITS: Int = 4096

// A guard within the integrality tolerance of its value relaxes its row by the coefficient times that tolerance, so a
// wider row takes a slack instead.
internal val MAX_GUARD_COEFFICIENT: BigFraction = BigFraction.ofLong(10_000L)

// Exact linear search: the refutations of its compact frontier and the work spent on them, and the memory of the bound
// coverage it retains.
internal const val FRONTIER_REFUTATION_MAX_ENTRIES: Int = 32
internal const val FRONTIER_REFUTATION_MAX_WORK: Long = 160_000L
internal const val MAX_RETAINED_COVERAGE_BYTES: Long = 512L * 1024L * 1024L

// Nonlinear completion of finite leaves: the candidates of the first pass and the factor each later pass grows by.
internal const val INITIAL_LEAF_CANDIDATES: Long = 64L
internal const val LEAF_CANDIDATE_GROWTH: Long = 4L

// Bounds one neighborhood completion, so an undecidable one yields to the next move.
internal const val NONLINEAR_NEIGHBORHOOD_CANDIDATES: Long = 16L

// Bounds one neighborhood traversal, so an undecidable one yields to the next move.
internal const val QUADRATIC_NEIGHBORHOOD_DECISIONS: Long = 1024L

// Variables projected from a weighted clause relaxation between charges and cancellation polls.
internal const val CLAUSE_PROJECTION_BATCH: Long = 1_024L

// Polls one publication may spend narrowing its algebraic values.
internal const val PUBLICATION_NARROWING_POLLS: Int = 1 shl 16
