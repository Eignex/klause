package com.eignex.klause.lp

// Every float margin of the model-facing LP layer, in one place so that each can be read against the others. Both
// belong to interval propagation over mixed real rows.

// Relative widening of a derived bound (~9 * UNIT_ROUNDOFF, generous next to binary64's `2⁻⁵³` unit roundoff
// so it also covers `Long`→`Double` conversion of wide bounds).
internal const val REAL_FBBT_ROUNDING_MARGIN: Double = 1e-15

// Integer bounds of this magnitude are not derived: stays below `Long.MAX_VALUE / 2` so `Double`→`Long`
// rounding cannot overflow 64-bit signed integers.
internal const val REAL_FBBT_CANDIDATE_LIMIT: Double = 4.0e18
