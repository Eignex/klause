package com.eignex.klause.lp.engine

import com.eignex.klause.simplex.basis.IndexedVector

internal interface SimplexPhasePricing {
    fun objectiveDuals(): DoubleArray

    // Every column's product with values in one sparse pass, uncharged; the next call reuses the array.
    fun columnProducts(values: DoubleArray): DoubleArray

    // What a single column dot charges, so a pass reading `columnProducts` spends the same work budget.
    fun chargeColumn(column: Int)
}

internal interface PrimalBasisOperations : SimplexPhasePricing {
    fun basicValues(out: DoubleArray): DoubleArray
    fun transposeGradient(gradient: DoubleArray, out: DoubleArray)
    fun pivotalRow(row: Int): IndexedVector
    fun spike(column: Int): IndexedVector
    fun refactorAtSafePoint(): PrimalPhaseRefactor?
    fun foldPivot(row: Int, entering: Int, leaving: Int, withPivotEta: Boolean = false): PivotFold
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
