package com.eignex.klause.bnb

internal fun rootNode(
    bound: Double = Double.NEGATIVE_INFINITY,
    id: Long = 1L,
    parentLpObjective: Double = bound,
) = BnbNode(
    id = id, parent = null, depth = 0, boundChanges = emptyList(), localRows = emptyList(),
    dualBound = bound, exactDualBound = null, warmBasis = null,
    branchColumn = -1, branchUpper = false, branchFraction = Double.NaN,
    parentLpObjective = parentLpObjective, estimate = bound,
)

internal fun relaxationOptimum(objective: Double, primal: DoubleArray, iterations: Int = 1) =
    BnbNodeLpResult.Optimal(
        objective = objective,
        certifiedBound = objective,
        exactBound = null,
        primal = primal,
        duals = DoubleArray(0),
        basis = null,
        iterations = iterations,
    )
