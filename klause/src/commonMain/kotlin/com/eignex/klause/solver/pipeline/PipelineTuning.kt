package com.eignex.klause.solver.pipeline

// Every tuning constant of the solve pipeline that is not a float margin, in one place so that each can be read
// against the others.

// Nonlinear completion of finite leaves: the candidates of the first pass and the factor each later pass grows by.
internal const val INITIAL_LEAF_CANDIDATES: Long = 64L
internal const val LEAF_CANDIDATE_GROWTH: Long = 4L

// Bounds one neighborhood completion, so an undecidable one yields to the next move.
internal const val NONLINEAR_NEIGHBORHOOD_CANDIDATES: Long = 16L

// Bounds one neighborhood traversal, so an undecidable one yields to the next move.
internal const val QUADRATIC_NEIGHBORHOOD_DECISIONS: Long = 1024L
