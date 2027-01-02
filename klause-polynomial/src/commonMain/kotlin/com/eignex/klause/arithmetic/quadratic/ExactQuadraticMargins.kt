package com.eignex.klause.arithmetic.quadratic

// Scaled primal residual and dual multiplier cutoffs used to extract candidate active inequality sets from
// the numerical IPM iterate before exact rational KKT certification; mismatches are repaired or rejected
// in exact arithmetic without affecting soundness.
internal const val QP_EXACT_IPM_STRICT_RESIDUAL_TOL: Double = 1e-8
internal const val QP_EXACT_IPM_TIGHT_RESIDUAL_TOL: Double = 1e-6
internal const val QP_EXACT_IPM_LOOSE_RESIDUAL_TOL: Double = 1e-4
internal const val QP_EXACT_IPM_ACTIVE_DUAL_TOL: Double = 1e-7
