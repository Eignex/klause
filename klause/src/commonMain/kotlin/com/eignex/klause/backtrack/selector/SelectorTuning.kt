package com.eignex.klause.backtrack.selector

// Every tuning constant of the variable and value selectors that is not an option default, in one place so that each
// can be read against the others.

// Larger domains use the lazy Fisher-Yates so an unconsumed tail, the common case, costs nothing.
internal const val INDOMAIN_EAGER_MAX: Int = 32

// Features of the regression variable selector.
internal const val REGRESSION_PROP_SQUASH: Double = 16.0
internal const val REGRESSION_ACTIVITY_DECAY: Double = 0.95
internal const val REGRESSION_RESCALE_THRESHOLD: Double = 1e100
