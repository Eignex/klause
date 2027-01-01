package com.eignex.klause.arithmetic.quadratic

import com.eignex.klause.InternalKlauseApi

// Heuristic tuning constants for numerical quadratic algebra and the direct convex QP IPM solver.
// Every limit falls back cleanly to spatial branch-and-bound when exceeded; none ever drops soundness.

// Maximum Gershgorin diagonal-shift retry attempts when certifying a strictly PD block whose shifted
// factorization loses exactness on previously dyadic rows; exceeding keeps the unshifted residual bound.
@InternalKlauseApi
const val QP_PSD_GERSHGORIN_MAX_ATTEMPTS: Int = 3

// Maximum sweeps in cyclic Jacobi symmetric eigendecomposition; exceeding returns null and keeps the
// original bilinear formulation.
@InternalKlauseApi
const val QP_EIGEN_MAX_SWEEPS: Int = 50

// Maximum dense Hessian component dimension factored with dense pivoted LDL^T during convexity detection;
// larger components decline direct convex QP solving and fall back to spatial B&B.
@InternalKlauseApi
const val QP_MAX_DENSE_COMPONENT_DIM: Int = 512

// Maximum KKT system dimension (primal variables + slacks + equality rows) accepted by the direct IPM
// solver before falling back to spatial B&B.
@InternalKlauseApi
const val QP_IPM_MAX_KKT_DIM: Int = 4096

// Maximum symbolic nonzeros allowed in the sparse LDL^T factor L before declining direct IPM (bounds
// memory on dense constraint matrices and falls back cleanly to spatial B&B).
@InternalKlauseApi
const val QP_IPM_MAX_FACTOR_NNZ: Int = 2_000_000

// Maximum Mehrotra predictor-corrector iterations; exceeding returns the best feasible/dual iterate
// reached so far and lets spatial B&B continue if the gap is not closed.
@InternalKlauseApi
const val QP_IPM_MAX_ITERATIONS: Int = 80

// Maximum iterative-refinement steps per KKT linear solve to eliminate regularization bias.
@InternalKlauseApi
const val QP_IPM_MAX_REFINEMENT_STEPS: Int = 3

// Minimum-degree ordering cutoff: KKT systems at or below this size use natural ordering directly;
// larger systems run greedy minimum-degree ordering to reduce LDL^T fill-in.
@InternalKlauseApi
const val QP_LDL_MIN_DEGREE_THRESHOLD: Int = 32

// Maximum strict-margin dual-repair passes for open-sided linear columns before trying the elastic
// flat-ray fallback; exceeding declines dual certification cleanly and lets spatial B&B continue.
@InternalKlauseApi
const val QP_DUAL_REPAIR_MAX_PASSES: Int = 2

// Maximum count of open-sided variables simultaneously absorbed via dense Neumann-series inversion across
// singular PSD factors and equality rows; exceeding declines dual certification cleanly and lets spatial
// B&B continue.
@InternalKlauseApi
const val QP_DUAL_ABSORB_MAX_DIM: Int = 64

// Maximum exact rational active-set KKT refinement steps per starting active set during exact convex QP
// certification; exceeding stops refining that seed and falls back to remaining seeds or exact CAD.
@InternalKlauseApi
const val QP_EXACT_ACTIVE_SET_MAX_STEPS: Int = 64
