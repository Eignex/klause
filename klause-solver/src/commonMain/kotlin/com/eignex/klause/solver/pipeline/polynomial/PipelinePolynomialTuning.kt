package com.eignex.klause.solver.pipeline.polynomial

import com.eignex.klause.theory.qfnra.MAX_WITNESS_WORK

// Tuning constants for the polynomial pipeline: real-column local search completion and independent block batching.

// Maximum denominator for continued-fraction rational snapping when testing a polished floating-point candidate
// against exact `QfNra`; keeps rational point probes compact while recovering simple exact fractions before
// widening to an isolating box.
internal const val QFNRA_LS_SNAP_MAX_DENOMINATOR: Long = 1_000L

// Denominator of the isolating rational half-width (`1 / QFNRA_LS_BOX_DENOMINATOR`) around a polished real
// candidate when exact point snapping does not certify a witness (such as irrational algebraic roots), letting
// `QfNra` isolate roots inside a narrow box without forcing a global decomposition; a refuted or undecided box
// yields control so local search restarts in another basin.
internal const val QFNRA_LS_BOX_DENOMINATOR: Long = 100L

// Initial polynomial arithmetic work allowance for a single isolating-box `QfNra` probe when snapped point
// certification fails; follows [MAX_WITNESS_WORK], the exact theory's witness-probe allowance. When exceeded,
// the box probe returns undecided and doubles the allowance for the next probe so runaway projections yield
// quickly to another local-search basin while harder isolating boxes stay reachable as solve work accumulates.
internal const val QFNRA_LS_BOX_WORK_INITIAL: Long = MAX_WITNESS_WORK

// Above POLYNOMIAL_BLOCK_COMPACTION_MIN_GROUPS remaining components, tiny finite blocks merge into one batch per
// discrete kind (pure-Boolean and bounded-integer), matching the finite and open-linear compaction threshold so
// thousands of small disconnected clause or discrete blocks do not each open a native SAT session.
internal const val POLYNOMIAL_BLOCK_COMPACTION_MIN_GROUPS: Int = 8

// Maximum factor count for a remaining pure-Boolean component to merge into the finite Boolean batch once
// compaction activates. Small disconnected clause blocks solve together in one CDCL session while larger finite
// Boolean subproblems remain separate so an easy refutation is not blocked by a hard component.
internal const val POLYNOMIAL_TINY_BOOL_MAX_FACTORS: Int = 32

// Maximum factor count for a remaining bounded-integer component to merge into the finite integer batch once
// compaction activates, matching the finite and open-linear tiny-block cap so harder CP blocks stay apart.
internal const val POLYNOMIAL_TINY_INT_MAX_FACTORS: Int = 4

// Maximum total component count for which direct-resolved blocks emit individual outcome entries in telemetry;
// above this cap, direct-resolved blocks emit one batch outcome string to avoid bloating stats on large models.
internal const val POLYNOMIAL_MAX_INDIVIDUAL_OUTCOMES: Int = 64

// Bounded FIFO capacity of recently refuted discrete assignments or conflict cores cached per symbolic
// local-search run so repeated candidates skip redundant exact-theory calls; exceeding it evicts the oldest
// entry while keeping memory bounded.
internal const val SYMBOLIC_LS_REFUTED_CACHE_CAPACITY: Int = 256

// Maximum bit width allowed when evaluating a pure-discrete polynomial conjunct during local-search refutation
// attribution; exceeding it skips exact evaluation for that conjunct so high-degree powers cannot stall feedback.
internal const val POLYNOMIAL_GUIDE_REFUTATION_EVAL_MAX_BITS: Int = 1024

// Maximum arithmetic steps spent evaluating pure-discrete conjuncts to attribute one symbolic local-search
// refutation to guide factors; when exceeded, attribution stops and returns the factors found so far (or empty,
// triggering zero-feedback backoff).
internal const val POLYNOMIAL_GUIDE_REFUTATION_EVAL_BUDGET: Long = 4096L
