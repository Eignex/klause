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

internal enum class PrimalPhaseRefactor {
    UNCHANGED,
    RESTART,
    BASIS_CHANGED,
    FAILED,
}

internal enum class PrimalPhaseResult {
    COMPLETE,
    RESTART,
    BASIS_CHANGED,
    FAILED,
    NUMERICAL_FAILURE,
    INFEASIBLE,
    UNBOUNDED,
}

internal enum class PivotFold {
    UPDATED,

    // The refactor policy rebuilt the same basis.
    REBUILT,

    // A residual quality trigger rebuilt the same basis; primal phases spend the shared restart budget.
    RESIDUAL_REBUILT,

    // Numerical repair installed a different ordered basis; iteration-local state must be abandoned.
    BASIS_CHANGED,

    FAILED,
}
