package com.eignex.klause.stats

import com.eignex.klause.InternalKlauseApi
import com.eignex.kumulant.stat.summary.CountStat
import com.eignex.kumulant.stat.summary.SumResult

/**
 * Scheduling-specific bound prunes: nodes cut by the Lagrangian bound or by the Cumulative
 * energetic-reasoning check. Zero outside scheduling models. See [SolveStats].
 */
data class SchedulingStats(
    /** Nodes pruned by the Lagrangian bound. */
    val lagrangianPruned: SumResult = ZERO_COUNT,
    /** Nodes pruned by the Cumulative energetic-reasoning check. */
    val energeticPruned: SumResult = ZERO_COUNT,
) {
    /** Combine two workers' scheduling prune counts (additive). */
    fun mergedWith(o: SchedulingStats): SchedulingStats = SchedulingStats(
        lagrangianPruned = lagrangianPruned + o.lagrangianPruned,
        energeticPruned = energeticPruned + o.energeticPruned,
    )
}

@InternalKlauseApi
class SchedulingStatsSink {
    val lagrangianPruned: CountStat = CountStat()
    val energeticPruned: CountStat = CountStat()

    fun observeLagrangianPrune() = lagrangianPruned.update(1.0)
    fun observeEnergeticPrune() = energeticPruned.update(1.0)

    fun snapshot(): SchedulingStats = SchedulingStats(
        lagrangianPruned = lagrangianPruned.read(),
        energeticPruned = energeticPruned.read(),
    )
}
