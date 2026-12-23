package com.eignex.klause.factor.arithmetic

// Every float margin with which local search grades a real residual, in one place so that each can be read
// against the others. Real rows multiply the first two by the row's scale.

// A residual within the tolerance is no violation; a larger one counts one degree per unit.
internal const val REAL_RESIDUAL_TOLERANCE: Double = 1e-9
internal const val REAL_RESIDUAL_UNIT: Double = 1e-6

// Tolerance per scale of a real row whose only error is the rounding of its own evaluation.
internal const val REAL_EXACT_ROUNDING_TOLERANCE: Double = 1e-14
