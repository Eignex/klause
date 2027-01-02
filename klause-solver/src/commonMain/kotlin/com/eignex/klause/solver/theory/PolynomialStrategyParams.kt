package com.eignex.klause.solver.theory

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.localsearch.LocalSearchParams
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.resources.NodeBudget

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
        require(backtrack.assumptions.isEmpty && backtrack.assumptions.deductions.isEmpty) {
            "pass assumptions through PolynomialStrategyParams.assumptions instead of backtrack.assumptions"
        }
        require(localSearch.assumptions.isEmpty && localSearch.assumptions.deductions.isEmpty) {
            "pass assumptions through PolynomialStrategyParams.assumptions instead of localSearch.assumptions"
        }
    }

    // The allowance shared by every arm when the invocation sets none of its own.
    internal val nodeBudget: NodeBudget? get() = backtrack.nodeBudget ?: localSearch.nodeBudget

    internal fun nodeBudget(engine: FiniteEngine): NodeBudget? =
        if (engine.isWitnessOnly) localSearch.nodeBudget else nodeBudget

    internal fun portfolioSeed(engine: FiniteEngine): Long? =
        if (engine == FiniteEngine.BACKTRACK) backtrack.randomSeed else localSearch.randomSeed
}
