package com.eignex.klause.lp

// Every tuning constant of the model-facing LP layer that is not a float margin, in one place so that each can be
// read against the others. The float margins are in `LpMargins.kt`.

// Hull encodings. Larger ones are skipped (leaving enforcement to CP): their selector and arc columns would dominate
// the LP.
internal const val MAX_TABLE_TUPLES: Int = 1024
internal const val MAX_NVALUE_CELLS: Int = 1024
internal const val MAX_GCC_CELLS: Int = 1024
internal const val MAX_REGULAR_ARCS: Int = 4096
internal const val MAX_MDD_ARCS: Int = 4096
internal const val MAX_ELEMENT_CHOICES: Int = 1024

// Presolve-time OBBT may run with no deadline, and each re-solve refactorizes on a large model; remaining open sides
// stay unclosed for structural bounds or the open solver.
internal const val OBBT_MAX_SIDE_SOLVES: Int = 128

// Above this the initial factorization alone is an uninterruptible multi-minute call; switches from full-model OBBT
// to weaker per-variable neighborhood OBBT.
internal const val OBBT_MAX_LP_ROWS: Int = 5_000

// Small enough for an instant factorization, large enough to span a variable's local bounding structure; farther rows
// are omitted from the neighborhood relaxation.
internal const val OBBT_NEIGHBORHOOD_ROWS: Int = 512

// A long dependency chain could take many interval-propagation passes; the residual is left to the LP pass.
internal const val FBBT_MAX_PASSES: Int = 16

// Bounds the overrun on a wide model without the poll showing up next to the row work.
internal const val FBBT_CANCEL_POLL: Int = 64

// Work units relative to one simplex op: per term propagated by the interval prefilter, per entry of an exactly
// certified probe, and per big-integer term touched by the exact bound refutation.
internal const val FBBT_WORK_WEIGHT: Long = 10L
internal const val LP_CERTIFY_WORK_WEIGHT: Long = 183L
internal const val EXACT_REFUTATION_WORK_WEIGHT: Long = 161L

// Exact bound refutation. Enough sweeps for a long implication chain, few enough that a slowly-converging system
// still stops; exceeding exits with no conclusion and falls through to the LP or open solver.
internal const val MAX_REFUTATION_ROUNDS: Int = 64

// A runaway backstop: at most one definition per variable can be eliminated; exceeding proceeds to divisibility and
// interval propagation on partially reduced rows.
internal const val MAX_REFUTATION_ELIMINATIONS: Int = 4096

// Substitution densifies rows; past this width elimination stops early, keeping rows rewritten so far.
internal const val MAX_REFUTATION_ROW_TERMS: Int = 512

// Source LP funding. Every admission attempt consumes work even when it declines or resumes a retained query;
// exceeding SOURCE_LP_DEFAULT_MAX_OPERATIONS declines subsequent non-resumed admissions; exceeding a quantum pauses
// the slice and resumes on the next quantum.
internal const val SOURCE_LP_DEFAULT_MAX_OPERATIONS: Int = 256
internal const val SOURCE_LP_ADMISSION_WORK: Long = 1024L
internal const val SOURCE_LP_WORK_QUANTUM: Long = 20_000_000L
