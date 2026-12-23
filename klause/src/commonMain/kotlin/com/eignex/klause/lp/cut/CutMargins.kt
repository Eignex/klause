package com.eignex.klause.lp.cut

// Every float margin of cut separation and the cut pool, in one place so that each can be read against the
// others and against the tolerances of the LP point they are applied to.

// A candidate cut counts as violated when the LP point misses it by more than this.
internal const val CUT_VIOLATION_TOLERANCE: Double = 1e-6

// An LP value this close to an integer is integral to a separator.
internal const val CUT_FRACTION_TOLERANCE: Double = 1e-6

// A pooled cut is active when its slack at the LP point is within this.
internal const val CUT_ACTIVE_TOLERANCE: Double = 1e-6

// Flow on an arc of the circuit support graph below which the arc is absent.
internal const val CIRCUIT_FLOW_TOLERANCE: Double = 1e-6

// Distance, in units of the cut's norm, by which a cut must separate the LP point to be kept.
internal const val MIN_CUT_EFFICACY: Double = 1e-4

// Coefficient range of a numerical model cut: the smallest and largest magnitude, and the largest ratio of the two.
internal const val MODEL_CUT_MIN_COEFF: Double = 1e-9
internal const val MODEL_CUT_MAX_COEFF: Double = 1e9
internal const val MODEL_CUT_MAX_DYNAMISM: Double = 1e8
