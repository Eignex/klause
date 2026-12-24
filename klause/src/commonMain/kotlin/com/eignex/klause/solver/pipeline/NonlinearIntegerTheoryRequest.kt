package com.eignex.klause.solver.pipeline

import com.eignex.klause.backtrack.NodeBudget
import com.eignex.klause.ir.NonlinearIntegerProblem
import com.eignex.klause.solver.plan.PreparedSourcePlan
import com.eignex.klause.solver.plan.prepareExecutionPlan

/** A source-preserving nonlinear integer satisfaction request, including mixed real constraints. */
class NonlinearIntegerTheoryRequest internal constructor(
    /** Original declarations and exact polynomial source formula. */
    val problem: NonlinearIntegerProblem,
    /** Shared immutable source ownership and exact declaration-to-numeric mapping. */
    val preparedPlan: PreparedSourcePlan,
) {
    internal constructor(problem: NonlinearIntegerProblem) : this(problem, problem.prepareExecutionPlan())
}

/** Select sound incomplete integer search with exact continuous completion. */
fun NonlinearIntegerProblem.pipelineRequest(): NonlinearIntegerTheoryRequest = NonlinearIntegerTheoryRequest(this)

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
