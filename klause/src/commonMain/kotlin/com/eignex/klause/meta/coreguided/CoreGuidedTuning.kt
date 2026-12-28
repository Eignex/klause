package com.eignex.klause.meta.coreguided

// Every tuning constant of core-guided optimization, in one place so that each can be read against the others.

// Core refinement skips trivial single-literal cores; larger cores are shrunk under work-funded budgets and keep
// the already-shrunk certified UNSAT subset when the budget is exceeded.
internal const val CORE_REFINEMENT_MIN_LITERALS: Int = 2

// Base work floor for standalone non-persistent refinement when no persistent query session is available.
// Larger solves fund additional work from the core-extracting query via CORE_REFINEMENT_WORK_DIVISOR.
internal const val CORE_AUTO_REFINEMENT_WORK_LIMIT: Long = 2_048L

// Work-funded propagation-work budgets for zero-decision core minimization on the persistent query session.
// Base and per-literal floors fund shrinking large cores at root; search-refuted queries additionally fund
// 1 / CORE_REFINEMENT_WORK_DIVISOR of their propagation work, while zero-decision queries fund
// CORE_REFINEMENT_ZERO_DECISION_WORK_MULTIPLIER passes for prefix bisection. When exceeded, the already-shrunk
// certified UNSAT subset is kept and OLL search continues.
internal const val CORE_REFINEMENT_SESSION_BASE_WORK: Long = 8_192L
internal const val CORE_REFINEMENT_SESSION_PER_LITERAL_WORK: Long = 512L
internal const val CORE_REFINEMENT_WORK_DIVISOR: Long = 4L
internal const val CORE_REFINEMENT_ZERO_DECISION_WORK_MULTIPLIER: Long = 8L

// Initial active-time trial for a deferred mixed-portfolio core worker. When exceeded without completing a
// productive core, the worker retires so non-core-friendly models do not stall; productive cores extend it.
internal const val CORE_CONTINUATION_INITIAL_MILLIS: Long = 2_000L

// Reserves 1 / denominator of the caller's remaining wall time for peer workers when funding a productive
// continuation; if the resulting grant cannot extend the active limit, no continuation is granted.
internal const val CORE_CONTINUATION_PEER_SHARE_DENOMINATOR: Long = 4L

// Short low-LBD clauses carried across query rebuilds on non-persistent lanes after totalizer additions. Excess
// older clauses are evicted in recency order; search stays sound and continues learning on the rebuilt solver.
internal const val CORE_QUERY_LEARNING_MAX_CLAUSES: Int = 16

// Geometric divisor when stepping down the stratification threshold across dense distinct weights, keeping
// stratum transitions logarithmic in weight span while still jumping across larger weight gaps.
internal const val CORE_STRATIFY_STEP_DIVISOR: Long = 2L
