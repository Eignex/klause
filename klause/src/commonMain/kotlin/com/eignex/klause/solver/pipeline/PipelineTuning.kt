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

// Nonlinear completion of finite leaves: the candidates of the first pass and the factor each later pass grows by.
internal const val INITIAL_LEAF_CANDIDATES: Long = 64L
internal const val LEAF_CANDIDATE_GROWTH: Long = 4L

// Bounds one neighborhood completion, so an undecidable one yields to the next move.
internal const val NONLINEAR_NEIGHBORHOOD_CANDIDATES: Long = 16L

// Bounds one neighborhood traversal, so an undecidable one yields to the next move.
internal const val QUADRATIC_NEIGHBORHOOD_DECISIONS: Long = 1024L
