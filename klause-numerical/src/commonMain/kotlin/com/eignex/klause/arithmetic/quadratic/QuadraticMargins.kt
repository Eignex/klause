package com.eignex.klause.arithmetic.quadratic

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.util.UNIT_ROUNDOFF

// Every float margin of the numerical quadratic algebra and convex QP solver, in one place so that
// PSD detection, eigendecomposition, KKT regularization, and dual-bound certification agree.

// Pivoted LDL^T PSD pivot threshold relative to ||A||_inf: diagonals below -QP_PSD_NEGATIVE_PIVOT_TOL * norm
// declare the block indefinite; remaining pivots at or below QP_PSD_ZERO_PIVOT_TOL * norm terminate the
// positive-definite rank (checking remaining off-diagonals against QP_PSD_ZERO_PIVOT_TOL * norm).
@InternalKlauseApi
const val QP_PSD_NEGATIVE_PIVOT_TOL: Double = 1e-11

@InternalKlauseApi
const val QP_PSD_ZERO_PIVOT_TOL: Double = 1e-12

// Gershgorin diagonal-shift certification: tries shifting A by QP_PSD_GERSHGORIN_SHIFT_FACTOR * ||E||_inf,
// declining shifts above QP_PSD_MAX_SHIFT_RATIO * ||A||_inf so near-singular blocks are not over-shifted.
@InternalKlauseApi
const val QP_PSD_GERSHGORIN_SHIFT_FACTOR: Double = 2.0

@InternalKlauseApi
const val QP_PSD_MAX_SHIFT_RATIO: Double = 0.25

// Cyclic Jacobi off-diagonal convergence threshold relative to ||A||_inf (~64 * UNIT_ROUNDOFF), early-sweep
// skip threshold, per-entry skip factor, and negligible-eigenvalue cutoff relative to ||A||_inf.
@InternalKlauseApi
const val QP_EIGEN_CONVERGENCE_TOL: Double = 64.0 * UNIT_ROUNDOFF

@InternalKlauseApi
const val QP_EIGEN_INITIAL_SWEEP_THRESHOLD: Double = 0.2

@InternalKlauseApi
const val QP_EIGEN_SKIP_FACTOR: Double = 0.1

@InternalKlauseApi
const val QP_EIGEN_ZERO_TOL: Double = 1e-12

// Maximum residual-to-scale ratio allowed when replacing an indefinite quadratic block with its
// eigendecomposition in a spatial relaxation; larger residuals keep the original Product ops.
@InternalKlauseApi
const val QP_EIGEN_MAX_RELATIVE_RESIDUAL: Double = 1e-6

// Primal-dual KKT regularization floor and replacement pivot for sparse symmetric quasi-definite LDL^T
// (Vanderbei 1995): keeps singular PSD Hessians and rank-deficient constraint matrices nonsingular while
// iterative refinement removes regularization bias.
@InternalKlauseApi
const val QP_IPM_PRIMAL_REG: Double = 1e-11

@InternalKlauseApi
const val QP_IPM_DUAL_REG: Double = 1e-11

@InternalKlauseApi
const val QP_IPM_DYNAMIC_PIVOT_FLOOR: Double = 1e-14

@InternalKlauseApi
const val QP_IPM_DYNAMIC_PIVOT_REG: Double = 1e-12

// Iterative refinement stopping floor (~100 * UNIT_ROUNDOFF) and required residual contraction per step
// when polishing sparse SQD LDL^T solves.
@InternalKlauseApi
const val QP_LDL_REFINEMENT_STOP_RESIDUAL: Double = 1e-14

@InternalKlauseApi
const val QP_LDL_REFINEMENT_REQUIRED_DECREASE: Double = 0.8

// Mehrotra predictor-corrector step-to-boundary damping and centering bounds (Mehrotra 1992).
@InternalKlauseApi
const val QP_IPM_FRACTION_TO_BOUNDARY: Double = 0.995

@InternalKlauseApi
const val QP_IPM_MIN_CENTERING: Double = 1e-4

@InternalKlauseApi
const val QP_IPM_MAX_CENTERING: Double = 0.99

@InternalKlauseApi
const val QP_IPM_STEP_MIN_BARRIER: Double = 1e-16

// Initial interior-point placement margins: keep boxed variables at least QP_IPM_INIT_BOX_FRACTION of the
// half-width inside finite bounds, floor initial boxed slacks at QP_IPM_INIT_BOX_SLACK_SCALE * shiftFloor,
// and shift one-sided bounds by QP_IPM_INIT_SHIFT_FLOOR so slacks and duals start strictly positive.
@InternalKlauseApi
const val QP_IPM_INIT_SHIFT_FLOOR: Double = 1.0

@InternalKlauseApi
const val QP_IPM_INIT_BOX_FRACTION: Double = 0.1

@InternalKlauseApi
const val QP_IPM_INIT_BOX_SLACK_SCALE: Double = 0.01

// Stopping tolerance margins for the direct convex QP IPM solver: targets QP_IPM_STOP_TOL_RATIO times
// feasibilityTolerance (capped by QP_IPM_DEFAULT_TOL and floored at QP_IPM_STOP_TOL_FLOOR) for primal/dual
// residuals, and QP_IPM_COMPLEMENTARITY_TOL for the complementarity gap so weakly active bounds (whose
// primal error scales as sqrt(mu)) still settle within 1e-6; equality-only 1-step KKT uses
// QP_IPM_EQUALITY_STOP_RATIO.
@InternalKlauseApi
const val QP_IPM_DEFAULT_TOL: Double = 1e-9

@InternalKlauseApi
const val QP_IPM_COMPLEMENTARITY_TOL: Double = 1e-13

@InternalKlauseApi
const val QP_IPM_STOP_TOL_RATIO: Double = 1e-2

@InternalKlauseApi
const val QP_IPM_STOP_TOL_FLOOR: Double = 1e-11

@InternalKlauseApi
const val QP_IPM_EQUALITY_STOP_RATIO: Double = 0.1

// Negligible dual multiplier noise floor relative to max(||y||_inf, gradient scale) in pure-binary64 QP
// dual certification (matches FloatEvidence NEGLIGIBLE_DUAL = 1e-13).
@InternalKlauseApi
const val QP_DUAL_NEGLIGIBLE_MULTIPLIER: Double = 1e-13

// Dual-feasibility repair margins for open-sided linear and singular-block columns in pure-binary64 QP
// certification: targets max(QP_DUAL_REPAIR_ROUND_MULTIPLIER * roundErr, QP_DUAL_REPAIR_MARGIN * colScale)
// so repaired reduced costs clear rounding error after A^T y growth while keeping objective loss far below
// the 1e-7 optimality gap. Auxiliary scaled coordinates u = deltaY / scale clamp far-inactive bounds at
// QP_DUAL_REPAIR_BOUND_CLAMP so bNorm stays controlled while retaining 1e6 conditioning headroom, cap row
// primal slack weights at QP_DUAL_REPAIR_SLACK_WEIGHT_CAP to favor active rows without ill-conditioning,
// and solve the diagonal-Hessian repair QP at QP_DUAL_REPAIR_IPM_TOL (targeting 1e-11 scaled residual).
// When strict positive margins are infeasible (flat recession rays), the elastic fallback penalizes margin
// shortfall by QP_DUAL_REPAIR_ELASTIC_PENALTY and snaps multipliers within QP_DUAL_REPAIR_WHOLE_SNAP_TOL
// of an integer so zero-rounding cancellation can certify flat-ray columns.
@InternalKlauseApi
const val QP_DUAL_REPAIR_ROUND_MULTIPLIER: Double = 8.0

@InternalKlauseApi
const val QP_DUAL_REPAIR_MARGIN: Double = 1e-11

@InternalKlauseApi
const val QP_DUAL_REPAIR_BOUND_CLAMP: Double = 1e6

@InternalKlauseApi
const val QP_DUAL_REPAIR_SLACK_WEIGHT_CAP: Double = 1e3

@InternalKlauseApi
const val QP_DUAL_REPAIR_IPM_TOL: Double = 1e-9

@InternalKlauseApi
const val QP_DUAL_REPAIR_ELASTIC_PENALTY: Double = 1e4

@InternalKlauseApi
const val QP_DUAL_REPAIR_WHOLE_SNAP_TOL: Double = 1e-10

@InternalKlauseApi
const val QP_DUAL_REPAIR_PROGRESS_RATIO: Double = 0.5

// Maximum Neumann-series operator defect ||I - C R||_inf accepted when certifying exact-real open-residual
// absorption across singular PSD factors and equality rows; values below 1 prove C invertible in R^s and
// 0.5 keeps the amplification factor 1 / (1 - rho) <= 2.
@InternalKlauseApi
const val QP_DUAL_ABSORB_MAX_DEFECT: Double = 0.5

// Scaled primal residual and dual multiplier cutoffs used to extract candidate active inequality sets from
// the numerical IPM iterate before exact rational KKT certification; mismatches are repaired or rejected
// in exact arithmetic without affecting soundness.
@InternalKlauseApi
const val QP_EXACT_IPM_STRICT_RESIDUAL_TOL: Double = 1e-8

@InternalKlauseApi
const val QP_EXACT_IPM_TIGHT_RESIDUAL_TOL: Double = 1e-6

@InternalKlauseApi
const val QP_EXACT_IPM_LOOSE_RESIDUAL_TOL: Double = 1e-4

@InternalKlauseApi
const val QP_EXACT_IPM_ACTIVE_DUAL_TOL: Double = 1e-7
