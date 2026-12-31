package com.eignex.klause.arithmetic.nonlinear

import com.eignex.klause.InternalKlauseApi

// Every float margin of the point polish, in one place so that its two callers read the same values.

// The error at which a point is settled (~9 * UNIT_ROUNDOFF, binary64 precision floor) and the central-difference
// slope width (~cbrt(UNIT_ROUNDOFF), balancing O(h^2) truncation against O(u/h) rounding).
@InternalKlauseApi
const val POLISH_SETTLED: Double = 1e-15
internal const val POLISH_SLOPE_WIDTH: Double = 1e-6

// Conjugate gradients end early once the relative gradient norm drops below this share (fixed-node MINLP/QFNRA
// spatial A/B over 1e-10..1e-6, 2 seeds, tied verdicts and objectives).
internal const val POLISH_GRADIENT_DECREASE: Double = 1e-8

// Minimum relative objective improvement required for a projected objective-descent step to be accepted (avoids
// accepting rounding-noise steps along flat manifolds).
internal const val POLISH_OBJECTIVE_IMPROVE_TOL: Double = 1e-9

// Armijo sufficient-decrease slope for damped backtracking Newton steps (1/5 of the callers' default required
// decrease, standard c1 = 0.1): when a full Newton step overshoots curved nonconvex constraints, a halved step
// `alpha` is accepted once the residual drops by at least `POLISH_DAMPED_DECREASE_FRACTION * alpha`.
internal const val POLISH_DAMPED_DECREASE_FRACTION: Double = 0.1
