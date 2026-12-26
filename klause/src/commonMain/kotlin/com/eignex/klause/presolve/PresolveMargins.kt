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
