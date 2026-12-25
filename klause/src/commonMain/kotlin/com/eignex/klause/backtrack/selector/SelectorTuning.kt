package com.eignex.klause.backtrack.selector

// Fixed non-heuristic selector constants; heuristic selector tuning constants live in `BacktrackTuning`.

// Larger domains use the lazy Fisher-Yates so an unconsumed tail, the common case, costs nothing.
internal const val INDOMAIN_EAGER_MAX: Int = 32

// Binary64 overflow rescale guard for regression-selector activity increments.
internal const val REGRESSION_RESCALE_THRESHOLD: Double = 1e100
