package com.eignex.klause.solver.execution

import com.eignex.klause.backtrack.NodeBudget
import com.eignex.klause.solver.search.BooleanBranching
import com.eignex.klause.solver.search.SearchAtomRegistry
import com.eignex.klause.solver.search.SearchBrancher
import com.eignex.klause.solver.search.SearchDecisionBudget
import com.eignex.klause.solver.search.SearchNodePolicy
import com.eignex.klause.solver.search.SearchRun
import com.eignex.klause.solver.search.SearchRunObserver
import com.eignex.klause.solver.search.SearchSession
import com.eignex.klause.solver.search.SearchSolveParams
import com.eignex.klause.util.ExecutionControl

internal class TheoryTraversal(
    component: SearchBrancher,
    private val boolCount: Int,
    cancellation: ExecutionControl,
    private val maxDecisions: Long,
    private val budget: NodeBudget?,
) {
    val session = SearchSession(
        listOf(component), cancellation = cancellation, branchers = listOf(component),
        atoms = SearchAtomRegistry(boolCount),
    )

    fun openRun(
        nodePolicy: SearchNodePolicy,
        branching: BooleanBranching = BooleanBranching.SourceOrder(boolCount),
        observer: SearchRunObserver = SearchRunObserver.None,
    ): SearchRun = session.openRun(
        boolCount, SearchSolveParams(maxDecisions), branching,
        decisionBudget = SearchDecisionBudget {
            if (budget?.exhausted() == true) false else {
                budget?.spend()
                true
            }
        },
        observer = observer,
        nodePolicy = nodePolicy,
    )
}
