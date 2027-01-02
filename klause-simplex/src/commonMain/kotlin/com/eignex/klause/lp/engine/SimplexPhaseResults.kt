package com.eignex.klause.lp.engine

internal sealed interface TheoryProbe {
    data class Success(val nonFreeBasics: Int) : TheoryProbe

    data object ArithmeticDeclined : TheoryProbe

    data object ResourceStopped : TheoryProbe
}

internal enum class SimplexBasisRefactor {
    UNCHANGED,
    BASIS_CHANGED,
    FAILED,
}

internal enum class PrimalPhaseResult {
    COMPLETE,
    RESTART,
    FAILED,
    NUMERICAL_FAILURE,
    INFEASIBLE,
    UNBOUNDED,
}
