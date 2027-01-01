package com.eignex.klause.theory.qfnra

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.arithmetic.polynomial.PolynomialResource
import com.eignex.klause.util.AlgebraicReal

@InternalKlauseApi
sealed interface PolynomialObjectiveResult {
    @InternalKlauseApi
    data class Minimum(
        val assignment: QfNraAssignment,
        val value: AlgebraicReal,
        val attained: Boolean,
    ) : PolynomialObjectiveResult

    @InternalKlauseApi
    data class Unbounded(val assignment: QfNraAssignment) : PolynomialObjectiveResult

    @InternalKlauseApi
    data object Infeasible : PolynomialObjectiveResult

    @InternalKlauseApi
    data class Unknown(val resource: PolynomialResource? = null) : PolynomialObjectiveResult
}

@InternalKlauseApi
class PolynomialObjectiveExecution(val result: PolynomialObjectiveResult, val stats: QfNraStats)
