package com.eignex.klause.evidence

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.ir.NonlinearIntegerProblem
import com.eignex.klause.ir.PolynomialRealProblem
import com.eignex.klause.ir.Problem

@InternalKlauseApi
sealed interface QuadraticEngineSource {
    @InternalKlauseApi
    data class ExactIr(val problem: Problem) : QuadraticEngineSource

    @InternalKlauseApi
    data class Polynomial(val problem: PolynomialRealProblem) : QuadraticEngineSource

    @InternalKlauseApi
    data class NonlinearInteger(val problem: NonlinearIntegerProblem) : QuadraticEngineSource
}
