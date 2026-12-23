package com.eignex.klause.lp

// Every float margin of the model-facing LP layer, in one place so that each can be read against the others. Both
// belong to interval propagation over mixed real rows.

// Relative widening of a derived bound. Generous next to the `2⁻⁵³` unit roundoff so it also covers the
// `Long`→`Double` conversion of wide bounds.
internal const val REAL_FBBT_ROUNDING_MARGIN: Double = 1e-15

// Integer bounds of this magnitude are not derived: beyond it a double no longer resolves integers.
internal const val REAL_FBBT_CANDIDATE_LIMIT: Double = 4.0e18
