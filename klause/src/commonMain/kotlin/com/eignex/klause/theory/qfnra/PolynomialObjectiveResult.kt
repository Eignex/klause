package com.eignex.klause.theory.qfnra

import com.eignex.klause.arithmetic.polynomial.PolynomialResource
import com.eignex.klause.util.AlgebraicReal

internal sealed interface PolynomialObjectiveResult {
    val stats: QfNraStats

    data class Optimum(
        val value: AlgebraicReal,
        val assignment: QfNraAssignment,
        override val stats: QfNraStats,
    ) : PolynomialObjectiveResult

    data class Infimum(
        val value: AlgebraicReal,
        val incumbent: QfNraAssignment,
        override val stats: QfNraStats,
    ) : PolynomialObjectiveResult

    data class Unbounded(
        val incumbent: QfNraAssignment,
        override val stats: QfNraStats,
    ) : PolynomialObjectiveResult

    data class Infeasible(override val stats: QfNraStats) : PolynomialObjectiveResult
    data class Unknown(
        val reason: QfNraReason,
        override val stats: QfNraStats,
        val resource: PolynomialResource? = null,
    ) : PolynomialObjectiveResult
}
