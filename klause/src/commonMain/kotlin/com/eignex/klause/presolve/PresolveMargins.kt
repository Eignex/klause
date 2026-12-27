package com.eignex.klause.presolve

import com.eignex.klause.util.INTEGRAL_DOUBLE_LIMIT
import com.eignex.klause.util.UNIT_ROUNDOFF

// Every float margin of presolve, in one place so that each can be read against the others.

// Below `2⁵²` (`INTEGRAL_DOUBLE_LIMIT`), binary64 resolves fractional bits and every integer exactly.
internal const val SAFE_INT_DOUBLE_LIMIT: Double = INTEGRAL_DOUBLE_LIMIT

// Unit roundoff inflated for `γ(n) = n·u / (1 − n·u) ≤ n · HIGHAM_U` whenever `n · HIGHAM_U < 0.01`
// (Higham, 2002); derived directly from binary64 `UNIT_ROUNDOFF`.
internal const val HIGHAM_U: Double = UNIT_ROUNDOFF / 0.99

// Share of `absTolerance` a partial binary64 fixed-variable shift on a relaxed row may spend on Higham
// rounding error; keeping shift error an order of magnitude below `absTolerance` preserves row feasibility.
internal const val RELAXED_SUBSTITUTION_ERROR_FRACTION: Double = 0.1

// Underflow floor added to binary64 Higham rounding error bounds when evaluating all-fixed relaxed rows;
// sits well above binary64 `MIN_NORMAL` (~2.23e-308) so subnormal underflow cannot zero out a non-zero
// rounding bound, while remaining negligible next to any feasible tolerance.
internal const val RELAXED_ROUNDING_ERROR_FLOOR: Double = 1e-300

// A probed real bound is kept only when it moves by more than the larger of these to prevent Zeno cycling
// (fixed-node MINLP/QFNRA A/B scaling both by 0.1x and 10x over 2 seeds tied verdicts and objectives).
internal const val PROBE_REAL_MIN_ABS: Double = 1e-9
internal const val PROBE_REAL_MIN_REL: Double = 1e-6

// Implied real variable-bound lifting during probing: requires a meaningful fractional cut of the column's
// finite span and keeps the binary big-M coefficient inside a well-conditioned magnitude window so lifted
// rows strengthen the LP relaxation without distorting matrix equilibration.
internal const val PROBE_VBOUND_REAL_MIN_REL: Double = 1e-4
internal const val PROBE_VBOUND_REAL_TOL_MULTIPLE: Double = 16.0
internal const val PROBE_VBOUND_REAL_MIN_COEFF: Double = 1e-6
internal const val PROBE_VBOUND_REAL_MAX_COEFF: Double = 1e6

// Threshold pivoting ratio `|a_r| >= REAL_ELIM_PIVOT_RATIO * rowMaxAbs` for real equality elimination,
// matching FloatDependentEqualities to reject ill-conditioned pivots.
internal const val REAL_ELIM_PIVOT_RATIO: Double = 0.1

// Minimum absolute pivot magnitude `|a_r|` admitted for real column elimination; stays well above
// binary64 subnormal range so dividing by a tiny pivot cannot overflow witness reconstruction to infinity.
internal const val REAL_ELIM_MIN_PIVOT_ABS: Double = 1e-12

// Maximum `|a_r / a_s|` admitted when transferring finite bounds across a non-implied-free real doubleton
// equality; bounds the transferred tolerance width relative to the surviving column's own bound slack.
internal const val REAL_ELIM_DOUBLETON_MAX_RATIO: Double = 100.0

// Maximum substitution multiplier `|a_{qr} / a_r|` admitted when substituting a real equality into
// another row; caps numerical amplification and prevents catastrophic cancellation.
internal const val REAL_ELIM_MAX_MULTIPLIER: Double = 1e3

// Relative cancellation threshold for dropping a near-zero `c_j - mult * a_j` term during binary64
// real equality substitution (only when its activity error over the column's finite box stays within budget);
// sits conservatively above binary64 UNIT_ROUNDOFF.
internal const val REAL_ELIM_ZERO_CANCEL_REL: Double = 1e-13

// Share of `absTolerance` a real equality substitution may spend on binary64 RHS shift and cancellation error;
// matches RELAXED_SUBSTITUTION_ERROR_FRACTION so rewritten rows preserve feasibility tolerances.
internal const val REAL_ELIM_SHIFT_ERROR_FRACTION: Double = RELAXED_SUBSTITUTION_ERROR_FRACTION

// Safe binary64 operand magnitude window for Dekker exact-product checks in real elimination: stays far
// above subnormal underflow (`~2.2e-308`) and below `VELTKAMP_SPLIT` overflow (`~1.3e8 * 1e140 << 1.8e308`).
internal const val REAL_ELIM_DEKKER_MIN: Double = 1e-130
internal const val REAL_ELIM_DEKKER_MAX: Double = 1e140
