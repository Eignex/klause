package com.eignex.klause.solver.pipeline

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

// Companion searches: the work granted per millisecond.
internal const val COMPANION_WORK_PER_MS: Long = 5L

// Nonlinear completion of finite leaves: the candidates of the first pass and the factor each later pass grows by.
internal const val INITIAL_LEAF_CANDIDATES: Long = 64L
internal const val LEAF_CANDIDATE_GROWTH: Long = 4L

// Bounds one neighborhood completion, so an undecidable one yields to the next move.
internal const val NONLINEAR_NEIGHBORHOOD_CANDIDATES: Long = 16L

// Bounds one neighborhood traversal, so an undecidable one yields to the next move.
internal const val QUADRATIC_NEIGHBORHOOD_DECISIONS: Long = 1024L
