package com.eignex.klause.meta.coreguided

// Every tuning constant of core-guided optimization, in one place so that each can be read against the others.

// Core deletion refinement: cores or models outside these bounds keep the unrefined core and continue OLL search.
internal const val CORE_REFINEMENT_MIN_LITERALS: Int = 2
internal const val CORE_REFINEMENT_MAX_LITERALS: Int = 32
internal const val CORE_REFINEMENT_MAX_VARS: Long = 4_096L
internal const val CORE_REFINEMENT_MAX_FACTORS: Int = 4_096

// Auto-mode core refinement: cores outside the size range skip refinement; inside the range at most this many
// cheapest literals are probed under the auto work limit before keeping the unrefined core.
internal const val CORE_AUTO_REFINEMENT_MIN_LITERALS: Int = 3
internal const val CORE_AUTO_REFINEMENT_MAX_LITERALS: Int = 16
internal const val CORE_AUTO_REFINEMENT_CANDIDATES: Int = 2
internal const val CORE_AUTO_REFINEMENT_WORK_LIMIT: Long = 2_048L

// Initial active-time trial for a deferred mixed-portfolio core worker. When exceeded without completing a
// productive core, the worker retires so non-core-friendly models do not stall; productive cores extend it.
internal const val CORE_CONTINUATION_INITIAL_MILLIS: Long = 2_000L

// Reserves 1 / denominator of the caller's remaining wall time for peer workers when funding a productive
// continuation; if the resulting grant cannot extend the active limit, no continuation is granted.
internal const val CORE_CONTINUATION_PEER_SHARE_DENOMINATOR: Long = 4L

// Short low-LBD clauses carried across query rebuilds after totalizer additions. Excess older clauses are
// evicted in recency order; search stays sound and continues learning on the rebuilt solver.
internal const val CORE_QUERY_LEARNING_MAX_CLAUSES: Int = 512

// Geometric divisor when stepping down the stratification threshold across dense distinct weights, keeping
// stratum transitions logarithmic in weight span while still jumping across larger weight gaps.
internal const val CORE_STRATIFY_STEP_DIVISOR: Long = 2L

// Zero-decision propagation probes spent shrinking an over-approximate rebound seed core via prefix bisection.
// When exceeded, the already-shrunk certified UNSAT subset is kept and OLL search continues.
internal const val CORE_REBOUND_MINIMIZE_MAX_PROBES: Int = 64
