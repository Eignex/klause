package com.eignex.klause.presolve

import com.eignex.klause.util.INTEGRAL_DOUBLE_LIMIT
import com.eignex.klause.util.UNIT_ROUNDOFF

// Binary64 facts used by presolve, kept fixed while heuristic probe thresholds live in `PresolveTuning`.

// Below `2⁵²` (`INTEGRAL_DOUBLE_LIMIT`), binary64 resolves fractional bits and every integer exactly.
internal const val SAFE_INT_DOUBLE_LIMIT: Double = INTEGRAL_DOUBLE_LIMIT

// Unit roundoff inflated for `γ(n) = n·u / (1 − n·u) ≤ n · HIGHAM_U` whenever `n · HIGHAM_U < 0.01`
// (Higham, 2002); derived directly from binary64 `UNIT_ROUNDOFF`.
internal const val HIGHAM_U: Double = UNIT_ROUNDOFF / 0.99

// Share of `absTolerance` a partial binary64 fixed-variable shift on a relaxed row may spend on Higham
// rounding error; keeping shift error an order of magnitude below `absTolerance` preserves row feasibility.
internal const val RELAXED_SUBSTITUTION_ERROR_FRACTION: Double = 0.1
