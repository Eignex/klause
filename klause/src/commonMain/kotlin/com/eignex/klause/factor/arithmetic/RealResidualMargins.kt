package com.eignex.klause.factor.arithmetic

import com.eignex.klause.ir.SourceTolerance
import com.eignex.util.numbers.BigFraction

// Every float margin with which local search grades a real residual, in one place so that each can be read
// against the others. Real rows multiply the first two by the row's scale.

// Default solve tolerance matching `numericalSourceTolerance.absolute` (1e-7).
internal const val DEFAULT_REAL_SOLVE_TOLERANCE: Double = 1e-7

// Tolerance per scale of a real row whose only error is the binary64 rounding of its own evaluation
// (~90 * UNIT_ROUNDOFF).
internal const val REAL_EXACT_ROUNDING_TOLERANCE: Double = 1e-14

internal fun realResidualSolveTolerance(policy: SourceTolerance?): Double {
    if (policy == null || policy.isExact) return DEFAULT_REAL_SOLVE_TOLERANCE
    val abs = BigFraction.of(policy.absolute.numerator, policy.absolute.denominator).toDouble()
    val rel = BigFraction.of(policy.relative.numerator, policy.relative.denominator).toDouble()
    val raw = if (abs > 0.0) abs else rel
    return if (raw.isFinite() && raw > 0.0) raw else DEFAULT_REAL_SOLVE_TOLERANCE
}

// A residual within 0.01x the solve tolerance (floored at binary64 evaluation rounding) is no violation,
// driving local search comfortably inside the source's acceptance tolerance (1e-9 at default 1e-7).
internal fun realResidualTolerance(solveTolerance: Double = DEFAULT_REAL_SOLVE_TOLERANCE): Double =
    maxOf(REAL_EXACT_ROUNDING_TOLERANCE, 0.01 * solveTolerance)

// A violation above tolerance counts one degree per unit (10x the solve tolerance; 1e-6 at default 1e-7).
internal fun realResidualUnit(solveTolerance: Double = DEFAULT_REAL_SOLVE_TOLERANCE): Double =
    maxOf(REAL_EXACT_ROUNDING_TOLERANCE, 10.0 * solveTolerance)
