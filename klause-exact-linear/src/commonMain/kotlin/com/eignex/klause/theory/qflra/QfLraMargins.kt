package com.eignex.klause.theory.qflra

import com.eignex.klause.lp.engine.SIMPLEX_FEASIBILITY_TOLERANCE

// Every float margin of the linear theories, in one place so that each can be read against the others and against the
// tolerances of the LP engine underneath.

// Slack within which a row is tight at a relaxation point: follows the default primal feasibility tolerance of the
// float simplex (`1e-7`), plus a relative binary64 summation/scaling share (`~1e4 * UNIT_ROUNDOFF`) on large rows.
internal const val TIGHT_ROW_ABSOLUTE: Double = SIMPLEX_FEASIBILITY_TOLERANCE
internal const val TIGHT_ROW_RELATIVE: Double = 1e-12

// Share of the row's scale (`~1e7 * UNIT_ROUNDOFF`) within which that slack is only rounding noise, so rows seated
// to within rounding take pivots ahead of tolerance-admitted rows.
internal const val SEATED_ROW_RELATIVE: Double = 1e-9

// Maximum distance from an integer value or declared integer bound for a partial float LP primal to be retained as a
// hint point; matches the `1e-9` tight residual tolerance of `ExactFactorComparison.floatAccepts`.
internal const val FLOAT_HINT_INTEGER_TOLERANCE: Double = 1e-9

// Minimum strict-margin column value required to retain a partial float LP point for phase hints; below this the
// float point is not retained as a hint.
internal const val FLOAT_HINT_MIN_STRICT_MARGIN: Double = 1e-6
