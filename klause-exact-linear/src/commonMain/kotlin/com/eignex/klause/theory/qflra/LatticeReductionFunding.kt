package com.eignex.klause.theory.qflra

import com.eignex.klause.lp.LpTuning
import com.eignex.klause.lp.SourceLpBudget
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.lp.engine.SourceLpFunding
import com.eignex.klause.stats.SourceLpWorkStats

// Grants reductions as much work as the search around them has spent. A reduction then slows a search that needs none
// by at most a constant factor, and a search that splits without end keeps earning a larger attempt.
internal class LatticeReductionFunding(
    solveContext: () -> LpSolveContext,
    private val quantum: Long = LpTuning.DEFAULT.sourceLpWorkQuantum,
    onWork: (SourceLpWorkStats) -> Unit,
) {
    private val funding = SourceLpFunding(Long.MAX_VALUE, Long.MAX_VALUE)
    private val budget = SourceLpBudget(Int.MAX_VALUE, solveContext = solveContext, onWork = onWork,
        funding = funding)

    // One-shot reduction search shares the attempt's grant so stalled or discarded solves stay funded.
    val searchBudget = SourceLpBudget(Int.MAX_VALUE, solveContext = solveContext, onWork = onWork,
        funding = funding)

    private var searchWork = 0L
    private var needed = 0L
    private var lastGrant = 0L

    // Whether the last attempt ended for lack of work, which says nothing about its rows.
    var exhausted = false
        private set

    fun observeSearch(work: Long) {
        searchWork += minOf(work, Long.MAX_VALUE - searchWork)
    }

    private fun availableWork(): Long = quantum + minOf(searchWork, Long.MAX_VALUE - quantum) - funding.spent

    val hasAvailableWork: Boolean
        get() = availableWork().let { it > 0L && it >= needed }

    // `reduce` states the reduction and `fallback` a cheaper refutation, which half of the grant is kept for.
    fun attempt(
        reduce: (SourceLpBudget) -> ExactLiraReduction,
        fallback: (SourceLpBudget) -> ExactLiraReduction,
    ): ExactLiraReduction {
        val available = availableWork()
        exhausted = available <= 0L || available < needed
        if (exhausted) return ExactLiraReduction.Interrupted
        lastGrant = available
        funding.grant(available)
        var result = budget.withinHalfAllowance {
            reduce(budget).also { exhausted = it == ExactLiraReduction.Interrupted && funding.paused }
        }
        if (result == ExactLiraReduction.Interrupted) {
            result = fallback(budget)
            exhausted = result == ExactLiraReduction.Interrupted && (exhausted || funding.paused)
        }
        // Doubling keeps the total spent on unfinished attempts proportional to the one that succeeds.
        needed = if (exhausted) doubleSaturated(available) else 0L
        return result
    }

    fun completeSearch(productive: Boolean) {
        if (productive || !funding.paused) return
        exhausted = true
        needed = doubleSaturated(lastGrant)
    }

    private fun doubleSaturated(work: Long): Long = work + minOf(work, Long.MAX_VALUE - work)
}
