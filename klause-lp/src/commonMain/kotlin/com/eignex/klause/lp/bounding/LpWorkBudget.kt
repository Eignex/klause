package com.eignex.klause.lp.bounding

import com.eignex.klause.InternalKlauseApi

// The adaptive work budget of one node LP: stopping short while progressing raises the next budget, stalling among
// tied columns lowers it, and a clean optimum resets it to the size-derived value. It adapts from solve completion
// and dual degeneracy rather than prune counts, because pruning also depends on the incumbent, and budgets work
// rather than pivots, because a pivot costs far more on a dense basis.
@InternalKlauseApi
class LpWorkBudget(
    private val minOps: Long,
    private val maxOps: Long,
    initialOps: Long,
    private val tuning: LpBoundingTuning = LpBoundingTuning.DEFAULT,
) {
    private var next: Long = initialOps.coerceIn(minOps, maxOps)

    fun ops(): Long = next

    fun observe(reachedOptimum: Boolean, degenerateColumns: Int, columns: Int, sizeBudget: Long) {
        if (columns <= 0) return
        val degenerate = degenerateColumns >= tuning.workBudgetDegenerateShare * columns
        // Proportional to the tied share, so a mildly degenerate basis is barely punished.
        val shrink = (tuning.workBudgetShrinkScale * degenerateColumns) / columns
        next = when {
            !reachedOptimum && !degenerate -> next * 2
            !reachedOptimum -> next / maxOf(1, shrink)
            !degenerate -> sizeBudget
            else -> next / maxOf(1, 2 * shrink)
        }
        next = next.coerceIn(minOps, maxOps)
    }

    fun observeWorkStop() {
        next += minOf(next, maxOps - next)
    }
}
