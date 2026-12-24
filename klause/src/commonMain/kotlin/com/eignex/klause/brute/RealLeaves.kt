package com.eignex.klause.brute

import com.eignex.klause.localsearch.Completion
import com.eignex.klause.localsearch.LeafRealCompletion
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.validation.capturedRealAcceptance
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction

// Completes the real variables of the discrete assignments one walk visits, at the least value of objective when it
// weighs them. An assignment left open keeps the walk from proving anything about the space it exhausts.
internal class RealLeaves(problem: BakedProblem, objective: LinearObjective?) {
    private val completion = LeafRealCompletion(
        problem, objective, capturedRealAcceptance(problem, ExecutionControl.Never), settlesChoices = true,
    )

    // Whether some assignment could still have a completion, or a better one, that this walk did not find.
    var leftOpen = false
        private set

    // The ray along which objective descends without limit from the sample last returned.
    var descent: List<BigFraction>? = null
        private set

    fun complete(candidate: Sample): Sample? {
        val leaf = completion.completeLeaf(candidate, ExecutionControl.Never)
        if (leaf.open) leftOpen = true
        descent = leaf.direction
        return (leaf.completion as? Completion.Witness)?.sample
    }
}
