package com.eignex.klause.arithmetic.quadratic

import com.eignex.klause.util.UNIT_ROUNDOFF

// Every float margin of the numerical quadratic algebra and convex QP solver, in one place so that
// PSD detection, eigendecomposition, KKT regularization, and dual-bound certification agree.

// Pivoted LDL^T PSD pivot threshold relative to ||A||_inf: diagonals below -PSD_NEGATIVE_PIVOT_TOL * norm
// declare the block indefinite; remaining pivots at or below PSD_ZERO_PIVOT_TOL * norm terminate the
// positive-definite rank (checking remaining off-diagonals against PSD_ZERO_PIVOT_TOL * norm).
internal const val QP_PSD_NEGATIVE_PIVOT_TOL: Double = 1e-11
internal const val QP_PSD_ZERO_PIVOT_TOL: Double = 1e-12

// Relative diagonal shift multiplier when certifying a strictly positive-definite block with nonzero float
// residual via Gershgorin diagonal dominance: tries shifting by this multiple of ||E||_inf.
internal const val QP_PSD_GERSHGORIN_SHIFT_FACTOR: Double = 2.0

// Cyclic Jacobi off-diagonal convergence threshold relative to ||A||_inf (~64 * UNIT_ROUNDOFF) and
// relative eigenvalue drop threshold for negligible zero modes.
internal const val QP_EIGEN_CONVERGENCE_TOL: Double = 64.0 * UNIT_ROUNDOFF
internal const val QP_EIGEN_ZERO_TOL: Double = 1e-12

// Maximum residual-to-scale ratio allowed when replacing an indefinite quadratic block with its
// eigendecomposition in a spatial relaxation; larger residuals keep the original Product ops.
internal const val QP_EIGEN_MAX_RELATIVE_RESIDUAL: Double = 1e-6

// Primal-dual KKT regularization floor and replacement pivot for sparse symmetric quasi-definite LDL^T
// (Vanderbei 1995): keeps singular PSD Hessians and rank-deficient constraint matrices nonsingular while
// iterative refinement removes regularization bias.
internal const val QP_IPM_PRIMAL_REG: Double = 1e-11
internal const val QP_IPM_DUAL_REG: Double = 1e-11
internal const val QP_IPM_DYNAMIC_PIVOT_FLOOR: Double = 1e-14
internal const val QP_IPM_DYNAMIC_PIVOT_REG: Double = 1e-12

// Mehrotra predictor-corrector step-to-boundary damping and centering bounds (Mehrotra 1992).
internal const val QP_IPM_FRACTION_TO_BOUNDARY: Double = 0.995
internal const val QP_IPM_MIN_CENTERING: Double = 1e-4
internal const val QP_IPM_MAX_CENTERING: Double = 0.99
internal const val QP_IPM_STEP_MIN_BARRIER: Double = 1e-16

// Initial interior-point shift floor so slacks and bound multipliers begin strictly positive and well-centered.
internal const val QP_IPM_INIT_SHIFT_FLOOR: Double = 1.0

// Default stopping tolerance for primal feasibility, dual feasibility, and relative complementarity gap,
// chosen tightly below the 1e-6 source feasibility tolerance so the primal point is accepted and dual
// certification closes typical 1e-6..1e-4 optimality gaps cleanly.
internal const val QP_IPM_DEFAULT_TOL: Double = 1e-9

// Negligible dual multiplier noise floor relative to ||y||_inf in pure-binary64 QP dual certification
// (matches FloatEvidence NEGLIGIBLE_DUAL = 1e-13).
internal const val QP_DUAL_NEGLIGIBLE_MULTIPLIER: Double = 1e-13

// Rounding-error allowance factor for open-variable zero-reduced-cost tolerance in numerical dual
// certification: reduced costs within max(roundingError, QP_DUAL_OPEN_TOL_FACTOR * feasibilityTol * scale)
// on an open side absorb tiny KKT refinement residuals (~1e-12) without accepting real dual infeasibility.
internal const val QP_DUAL_OPEN_TOL_FACTOR: Double = 1e-6
