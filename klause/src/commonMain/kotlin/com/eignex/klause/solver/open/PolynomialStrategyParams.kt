package com.eignex.klause.solver.open

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.NodeBudget
import com.eignex.klause.localsearch.LocalSearchParams
import com.eignex.klause.solution.Assumptions

/** Finite strategy controls for polynomial satisfaction and finite-objective optimization. */
data class PolynomialStrategyParams(
    /** Complete finite traversal parameters; theory components are supplied by the pipeline. */
    val backtrack: BacktrackParams = BacktrackParams(),
    /** Finite heuristic walk parameters. Continuous completion is owned by the pipeline. */
    val localSearch: LocalSearchParams = LocalSearchParams(),
    /** Common finite pins captured for this invocation. */
    val assumptions: Assumptions = Assumptions.None,
    /** ALNS destroy/repair iteration cap; the maximum leaves it unlimited. */
    val alnsIterations: Int = Int.MAX_VALUE,
) {
    init {
        require(alnsIterations >= 0)
    }

    // The allowance shared by every arm when the invocation sets none of its own.
    internal val nodeBudget: NodeBudget? get() = backtrack.nodeBudget ?: localSearch.nodeBudget
}
