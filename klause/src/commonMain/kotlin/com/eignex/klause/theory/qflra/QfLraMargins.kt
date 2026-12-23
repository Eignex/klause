package com.eignex.klause.theory.qflra

// Every float margin of the linear theories, in one place so that each can be read against the others and against the
// tolerances of the LP engine underneath.

// Slack within which a row is tight at a relaxation point: the primal feasibility tolerance of the float simplex, and
// a share of the row's scale.
internal const val TIGHT_ROW_ABSOLUTE: Double = 1e-6
internal const val TIGHT_ROW_RELATIVE: Double = 1e-12

// Share of the row's scale within which that slack is only rounding noise.
internal const val SEATED_ROW_RELATIVE: Double = 1e-9
