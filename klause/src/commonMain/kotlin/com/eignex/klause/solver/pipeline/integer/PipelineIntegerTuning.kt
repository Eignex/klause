package com.eignex.klause.solver.pipeline.integer

// Every tuning constant of the nonlinear integer route, in one place so that each can be read against the others.

// Nonlinear completion of finite leaves: exceeding the pass limit truncates that leaf and deepens by multiplying
// the limit by LEAF_CANDIDATE_GROWTH on the next complete pass.
internal const val INITIAL_LEAF_CANDIDATES: Long = 64L
internal const val LEAF_CANDIDATE_GROWTH: Long = 4L

// Bounds one neighborhood completion, so an undecidable one yields to the next move.
internal const val NONLINEAR_NEIGHBORHOOD_CANDIDATES: Long = 16L

// Bounds one neighborhood traversal, so an undecidable one yields to the next move.
internal const val QUADRATIC_NEIGHBORHOOD_DECISIONS: Long = 1024L

// Caps optional root OBBT exact-LP probing when no tighter solve work cap applies; exceeding stops probing and
// proceeds with the bounds discovered so far without losing soundness or deductions.
internal const val NONLINEAR_ROOT_OBBT_WORK: Long = 262_144L

// CAD work granted at a node once a verified fractional real witness is already known (matching the witness probe
// budget); exceeding returns that fractional witness so branch-and-bound splits it instead of stalling in one cell.
internal const val NONLINEAR_NODE_CAD_FRACTIONAL_WORK: Long = 65_536L

// Initial per-node CAD work cutoff before falling back to an exact integer or Boolean partition split; exceeding
// closes the node's CAD query and multiplies the child cutoff by NONLINEAR_NODE_CAD_WORK_GROWTH so no deduction is
// lost for good given enough solve work.
internal const val NONLINEAR_NODE_CAD_INITIAL_WORK: Long = 262_144L

// Multiplicative CAD work growth on children created by a CAD-cutoff fallback split, funding deeper CAD progressively
// from the solve's work while letting easy branches prune cheaply.
internal const val NONLINEAR_NODE_CAD_WORK_GROWTH: Long = 2L
