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

// Independent open blocks: above OPEN_BLOCK_COMPACTION_MIN_GROUPS components, tiny blocks with at most
// OPEN_BLOCK_TINY_MAX_FACTORS factors merge into one batch so trivial components do not spin up a solver
// session each; OPEN_BLOCK_MIN_DEADLINE floors each block's deadline share so many components never shrink
// a block below startup cost.
internal const val OPEN_BLOCK_COMPACTION_MIN_GROUPS: Int = 8
internal const val OPEN_BLOCK_TINY_MAX_FACTORS: Int = 4
internal val OPEN_BLOCK_MIN_DEADLINE: Duration = 50.milliseconds

// Share of remaining solve time allotted to an exact branch ray or continuous-branch LP check per witness:
// half leaves room for subsequent descent rounds to keep improving or refuting; exceeding it cancels only
// the branch check and falls back to ordinary descent with the current incumbent.
internal const val OPEN_BRANCH_REFINEMENT_TIME_SHARE: Double = 0.5
