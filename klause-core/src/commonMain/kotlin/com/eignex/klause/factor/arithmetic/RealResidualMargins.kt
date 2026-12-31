package com.eignex.klause.factor.arithmetic

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.ir.SourceTolerance

// Every float margin with which local search grades a real residual, in one place so that each can be read
// against the others. Real rows multiply the first two by the row's scale.

// Default solve tolerance matching `numericalSourceTolerance.absolute` (1e-7).
@InternalKlauseApi
const val DEFAULT_REAL_SOLVE_TOLERANCE: Double = 1e-7

// Tolerance per scale of a real row whose only error is the binary64 rounding of its own evaluation
// (~90 * UNIT_ROUNDOFF).
@InternalKlauseApi
const val REAL_EXACT_ROUNDING_TOLERANCE: Double = 1e-14

@InternalKlauseApi
fun realResidualSolveTolerance(policy: SourceTolerance?): Double {
    if (policy == null || policy.isExact) return DEFAULT_REAL_SOLVE_TOLERANCE
    val raw = policy.leadingSlack()
    return if (raw.isFinite() && raw > 0.0) raw else DEFAULT_REAL_SOLVE_TOLERANCE
}

// A residual within 0.01x the solve tolerance (floored at binary64 evaluation rounding) is no violation,
// driving local search comfortably inside the source's acceptance tolerance (1e-9 at default 1e-7).
@InternalKlauseApi
fun realResidualTolerance(solveTolerance: Double = DEFAULT_REAL_SOLVE_TOLERANCE): Double =
    maxOf(REAL_EXACT_ROUNDING_TOLERANCE, 0.01 * solveTolerance)

// A violation above tolerance counts one degree per unit (10x the solve tolerance; 1e-6 at default 1e-7).
@InternalKlauseApi
fun realResidualUnit(solveTolerance: Double = DEFAULT_REAL_SOLVE_TOLERANCE): Double =
    maxOf(REAL_EXACT_ROUNDING_TOLERANCE, 10.0 * solveTolerance)
