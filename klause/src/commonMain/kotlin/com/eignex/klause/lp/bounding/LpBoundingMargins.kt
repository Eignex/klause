package com.eignex.klause.lp.bounding

// Every float margin of LP bounding, in one place so that each can be read against the others and against the
// tolerances of the LP point they are applied to.

// An omitted row joins the working set when the LP point misses it by more than this, relative to its right-hand side.
internal const val ROW_GENERATION_VIOLATION_TOLERANCE: Double = 1e-6

// Widening this slack only drops removals.
internal const val EQUALITY_PIN_TOLERANCE: Double = 1e-6
