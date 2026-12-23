package com.eignex.klause.theory.qflra

import com.eignex.klause.lp.SOURCE_LP_WORK_QUANTUM
import com.eignex.klause.lp.SourceLpBudget
import com.eignex.klause.lp.SourceLpFunding
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.solver.result.SourceLpWorkStats

// Grants reductions as much work as the search around them has spent. A reduction then slows a search that needs none
// by at most a constant factor, and a search that splits without end keeps earning a larger attempt.
internal class LatticeReductionFunding(
    solveContext: () -> LpSolveContext,
    private val quantum: Long = SOURCE_LP_WORK_QUANTUM,
    onWork: (SourceLpWorkStats) -> Unit,
) {
    private val funding = SourceLpFunding(Long.MAX_VALUE, Long.MAX_VALUE)
    private val budget = SourceLpBudget(Int.MAX_VALUE, solveContext = solveContext, onWork = onWork,
        funding = funding, boundedInput = false)

    // The search inside a finished reduction replaces the outer splits, so only its stop token bounds it.
    val searchBudget = SourceLpBudget(Int.MAX_VALUE, solveContext = solveContext, onWork = onWork,
        boundedInput = false)

    private var searchWork = 0L
    private var needed = 0L

    // Whether the last attempt ended for lack of work, which says nothing about its rows.
    var exhausted = false
        private set

    fun observeSearch(work: Long) {
        searchWork += minOf(work, Long.MAX_VALUE - searchWork)
    }

    // `reduce` states the reduction and `fallback` a cheaper refutation, which half of the grant is kept for.
    fun attempt(
        reduce: (SourceLpBudget) -> ExactLiraReduction,
        fallback: (SourceLpBudget) -> ExactLiraReduction,
    ): ExactLiraReduction {
        val earned = quantum + minOf(searchWork, Long.MAX_VALUE - quantum)
        val available = earned - funding.spent
        exhausted = available <= 0L || available < needed
        if (exhausted) return ExactLiraReduction.Interrupted
        funding.grant(available)
        var result = budget.withinHalfAllowance {
            reduce(budget).also { exhausted = it == ExactLiraReduction.Interrupted && funding.paused }
        }
        if (result == ExactLiraReduction.Interrupted) {
            result = fallback(budget)
            exhausted = result == ExactLiraReduction.Interrupted && (exhausted || funding.paused)
        }
        // Doubling keeps the total spent on unfinished attempts proportional to the one that succeeds.
        needed = if (exhausted) available + minOf(available, Long.MAX_VALUE - available) else 0L
        return result
    }
}
