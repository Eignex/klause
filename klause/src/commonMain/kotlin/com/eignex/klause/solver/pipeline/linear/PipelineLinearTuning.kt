package com.eignex.klause.solver.pipeline.linear

import kotlin.time.Duration
import kotlin.time.Duration.Companion.milliseconds

// Every tuning constant of the open linear route that is not a float margin, in one place so that each can be read
// against the others. The float margins are in `PipelineLinearMargins.kt`.

// Open portfolio.
internal const val OPEN_LS_ARMS: Int = 3

// The descent's least share of an optimizing run: half, the rest to local search.
internal const val OPEN_DESCENT_SHARE: Double = 0.5

// The theory's least share of a satisfaction run, the rest to local search: only the theory can refute.
internal const val OPEN_THEORY_SHARE: Double = 0.75

// Wall-clock ceiling on the seed LP, a small slice beside any portfolio budget (skipped in work-scheduled mode);
// exceeding starts local-search arms without an LP seed point.
internal val OPEN_SEED_BUDGET: Duration = 500.milliseconds

// Decision count at which pure-real automatic branching switches from source order to activity and Luby restarts.
internal const val REAL_LINEAR_RESTART_DECISIONS: Long = 768L

// Luby base unit in decisions for activity-driven open-theory restarts, matching the SAT backtrack preset.
internal const val OPEN_LUBY_RESTART_BASE: Long = 256L
