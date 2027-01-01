package com.eignex.klause.theory.qfnia

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.ir.NonlinearIntegerProblem
import com.eignex.klause.theory.qfnra.PolynomialCondition
import com.eignex.klause.theory.qfnra.QfNraParams
import com.eignex.klause.theory.qfnra.QfNraResult
import com.eignex.klause.theory.qfnra.QfNraStats

@InternalKlauseApi
data class NonlinearIntegerParams(
    val arithmetic: QfNraParams = QfNraParams(),
    val maximumCandidates: Long = Long.MAX_VALUE,
) {
    init {
        require(maximumCandidates >= 0)
    }
}

@InternalKlauseApi
data class NonlinearIntegerStats(
    val candidates: Long,
    val checks: Long,
    val polynomial: QfNraStats,
)

@InternalKlauseApi
data class NonlinearIntegerExecution(val result: QfNraResult, val stats: NonlinearIntegerStats)

@InternalKlauseApi
fun solveNonlinearIntegers(
    problem: NonlinearIntegerProblem,
    params: NonlinearIntegerParams = NonlinearIntegerParams(),
    condition: PolynomialCondition = PolynomialCondition(),
    sharedState: NonlinearIntegerSharedState? = null,
): NonlinearIntegerExecution = NonlinearIntegerCursor(problem, params, condition, sharedState = sharedState).use {
    requireNotNull(it.runSlice())
}
