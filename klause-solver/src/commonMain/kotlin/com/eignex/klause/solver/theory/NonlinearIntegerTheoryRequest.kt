package com.eignex.klause.solver.theory

import com.eignex.klause.ir.NonlinearIntegerProblem
import com.eignex.klause.solver.plan.PreparedSourcePlan
import com.eignex.klause.solver.resources.NodeBudget

// A source-preserving nonlinear integer satisfaction request, including mixed real constraints.
internal class NonlinearIntegerTheoryRequest(
    val problemOrNull: NonlinearIntegerProblem?,
    val preparedPlan: PreparedSourcePlan,
) {
    val problem: NonlinearIntegerProblem
        get() = checkNotNull(problemOrNull) { "numerical nonlinear integer request has no exact polynomial problem" }
}

/** Invocation controls for integer candidate search and exact source neighborhoods. */
data class NonlinearIntegerTheoryParams(
    /** Polynomial resource controls and call-scoped source assumptions. */
    val polynomial: PolynomialTheoryParams = PolynomialTheoryParams(),
    /** Whole-source integer candidate attempt cap; zero prevents search entry, the maximum leaves it unlimited. */
    val maximumCandidates: Long = Long.MAX_VALUE,
    /** Heuristic neighborhood move cap; zero prevents heuristic entry, the maximum leaves it unlimited. */
    val maximumMoves: Long = Long.MAX_VALUE,
    /** Containing decision/move allowance, shared across every strategy. */
    val nodeBudget: NodeBudget? = null,
) {
    init {
        require(maximumCandidates >= 0 && maximumMoves >= 0)
    }
}
