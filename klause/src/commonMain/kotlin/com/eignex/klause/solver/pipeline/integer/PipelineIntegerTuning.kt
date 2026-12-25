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

// Work budget for child-node spatial-LP envelope tightening (exact FBBT + one LP feasibility check); exceeding returns
// any bounds already tightened and leaves exact feasibility to CAD.
internal const val CHILD_ENVELOPE_WORK: Long = 8_192L
