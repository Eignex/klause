package com.eignex.klause.meta.coreguided

import com.eignex.klause.InternalKlauseApi

// Every tuning constant of core-guided optimization, in one place so that each can be read against the others.

// Core refinement skips trivial single-literal cores; larger cores are shrunk under work-funded budgets and keep
// the already-shrunk certified UNSAT subset when the budget is exceeded.
internal const val CORE_REFINEMENT_MIN_LITERALS: Int = 2

// Base work floor for standalone non-persistent refinement when no persistent query session is available.
// Larger solves fund additional work from the core-extracting query via CORE_REFINEMENT_WORK_DIVISOR.
internal const val CORE_AUTO_REFINEMENT_WORK_LIMIT: Long = 2_048L

// Initial active-time trial for a deferred mixed-portfolio core worker. When exceeded without completing a
// productive core, the worker retires so non-core-friendly models do not stall; productive cores extend it.
@InternalKlauseApi
const val CORE_CONTINUATION_INITIAL_MILLIS: Long = 2_000L

// Reserves 1 / denominator of the caller's remaining wall time for peer workers when funding a productive
// continuation; if the resulting grant cannot extend the active limit, no continuation is granted.
internal const val CORE_CONTINUATION_PEER_SHARE_DENOMINATOR: Long = 4L

// Work-funded propagation-work budgets for zero-decision core minimization on the persistent query session.
// When exceeded, the already-shrunk certified UNSAT subset is kept and OLL search continues:
// - BASE follows 4x CORE_AUTO_REFINEMENT_WORK_LIMIT (no per-core session build overhead, so the full floor
//   funds propagation probes on small root cores).
// - PER_LITERAL follows CORE_AUTO_REFINEMENT_WORK_LIMIT / 4 so large cores receive propagation budget linear
//   in literal count for prefix bisection instead of starving at the base floor.
// - WORK_DIVISOR follows CORE_CONTINUATION_PEER_SHARE_DENOMINATOR, capping search-refuted core minimization
//   at the same 1/4 share of the core-extracting query's propagation work.
// - ZERO_DECISION_WORK_MULTIPLIER follows 2x WORK_DIVISOR (8 BCP passes), covering ceil(log2(n)) bisection
//   probes on cores up to 256 literals when the query itself cost only one propagation pass.
internal const val CORE_REFINEMENT_SESSION_BASE_WORK: Long = 4L * CORE_AUTO_REFINEMENT_WORK_LIMIT
internal const val CORE_REFINEMENT_SESSION_PER_LITERAL_WORK: Long = CORE_AUTO_REFINEMENT_WORK_LIMIT / 4L
internal const val CORE_REFINEMENT_WORK_DIVISOR: Long = CORE_CONTINUATION_PEER_SHARE_DENOMINATOR
internal const val CORE_REFINEMENT_ZERO_DECISION_WORK_MULTIPLIER: Long = 2L * CORE_REFINEMENT_WORK_DIVISOR

// Short low-LBD clauses carried across query rebuilds on non-persistent lanes after totalizer additions. Excess
// older clauses are evicted in recency order; search stays sound and continues learning on the rebuilt solver.
internal const val CORE_QUERY_LEARNING_MAX_CLAUSES: Int = 16

// Geometric divisor when stepping down the stratification threshold across dense distinct weights, keeping
// stratum transitions logarithmic in weight span while still jumping across larger weight gaps.
internal const val CORE_STRATIFY_STEP_DIVISOR: Long = 2L
