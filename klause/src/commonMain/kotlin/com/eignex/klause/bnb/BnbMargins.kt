package com.eignex.klause.bnb

// Every float margin of the branch-and-bound engine and its spatial search, in one place so that each can
// be read against the others and against the tolerances of the LP engine underneath.

// A row holds at an LP point when its activity is within this of the bound, relative to the row's scale.
internal const val BNB_ROW_TOLERANCE: Double = 1e-7

// An LP value this close to an integer is integral.
internal const val BNB_INTEGRALITY_TOLERANCE: Double = 1e-6

// Reduced-cost fixing: reduced costs within the first are zero, and the second widens the move a reduced
// cost allows before it is rounded down.
internal const val REDUCED_COST_FIXING_TOLERANCE: Double = 1e-7
internal const val REDUCED_COST_FIXING_SAFETY: Double = 1e-6

// Root cut rounds stop when the bound gains no more than this share of its scale.
internal const val CUT_TAILING_OFF_RELATIVE: Double = 1e-5

// Pseudocost branching: the least gain a side scores, and the distance to an integer below which a
// branching records nothing.
internal const val PSEUDOCOST_SCORE_FLOOR: Double = 1e-6
internal const val PSEUDOCOST_FRACTION_FLOOR: Double = 1e-9

// Spatial point polish: the error at which a point is settled, the relative gradient decrease that ends a
// descent, and the relative width a slope is measured over.
internal const val POLISH_SETTLED: Double = 1e-15
internal const val POLISH_GRADIENT_DECREASE: Double = 1e-8
internal const val POLISH_SLOPE_WIDTH: Double = 1e-6

// Spatial propagation keeps a bound only when it moves by more than this share of its size.
internal const val SPATIAL_MIN_IMPROVEMENT: Double = 1e-9
internal const val SPATIAL_MIN_EXACT_IMPROVEMENT: Double = 1e-4
