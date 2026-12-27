package com.eignex.klause.backtrack

import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.propagation.CpSearchComponent
import com.eignex.klause.solver.search.FiniteFactorEnforcer
import com.eignex.klause.solver.search.SearchAtomRegistry
import com.eignex.klause.solver.search.SearchBrancher
import com.eignex.klause.solver.search.SearchComponent
import com.eignex.klause.solver.search.SearchComponentSet
import com.eignex.klause.solver.search.SearchExecutionControlAdapter
import com.eignex.klause.solver.search.SearchExecutionControls
import com.eignex.klause.solver.search.SearchSession

internal fun CpSearchComponent.bindPeers(problem: BakedProblem, peers: List<SearchComponent>) {
    val enforcers = peers.filterIsInstance<FiniteFactorEnforcer>()
    useEnforcingPeers(enforcers.flatMap { it.enforcingFiniteFactors(problem) }.toSet())
}

internal fun BacktrackParams.openFiniteSession(
    problem: BakedProblem,
    components: List<SearchComponent>,
    brancher: SearchBrancher,
    rebindable: Boolean,
    controls: SearchExecutionControls = SearchExecutionControlAdapter(cancellation),
): SearchSession {
    val atoms = if (effectiveIntegerRowLearning(problem) || (rebindable && problem.numIntVars > 0)) {
        SearchAtomRegistry(problem.numBoolVars)
    } else null
    return SearchComponentSet(components, branchers = listOf(brancher)).session(
        cancellation = controls.cancellation,
        learnedDb = sharedLearnedDb(),
        atoms = atoms,
        executionControls = controls,
    )
}
