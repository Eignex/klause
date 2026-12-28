package com.eignex.klause.factor.arithmetic

import com.eignex.klause.factor.compressExcess
import com.eignex.klause.factor.compressViolation
import kotlin.math.abs

internal fun numericalEqualityDegree(
    expected: Double,
    actual: Double,
    cap: Int,
    solveTolerance: Double = DEFAULT_REAL_SOLVE_TOLERANCE,
): Int {
    if (!expected.isFinite() || !actual.isFinite()) return compressViolation(Long.MAX_VALUE, cap)
    val scale = maxOf(1.0, abs(expected), abs(actual))
    val residual = abs(expected / scale - actual / scale)
    if (residual <= realResidualTolerance(solveTolerance)) return 0
    return compressExcess(residual, realResidualUnit(solveTolerance), cap)
}
