package com.eignex.klause.stats

import com.eignex.klause.InternalKlauseApi
import com.eignex.kumulant.stat.summary.CountStat
import com.eignex.kumulant.stat.summary.SumResult

/**
 * Conflict-analysis gate breakdown: conflicts whose 1UIP analysis produced no
 * usable learned clause. Their sum with [SearchStats.learnedClauses] approximates the
 * conflicts that reached analysis. See [SolveStats].
 */
data class ConflictAnalysisStats(
    /** Analysis produced no usable clause (a NotApplicable seed). */
    val notApplicable: SumResult = ZERO_COUNT,
    /** 1UIP clause was non-asserting (>1 literal at the conflict level) → chronological backtrack. */
    val nonAsserting: SumResult = ZERO_COUNT,
) {
    /** Combine two workers' conflict-analysis counts (additive). */
    fun mergedWith(o: ConflictAnalysisStats): ConflictAnalysisStats = ConflictAnalysisStats(
        notApplicable = notApplicable + o.notApplicable,
        nonAsserting = nonAsserting + o.nonAsserting,
    )
}

@InternalKlauseApi
class ConflictAnalysisStatsSink {
    val notApplicable: CountStat = CountStat()
    val nonAsserting: CountStat = CountStat()

    fun observeNotApplicable() = notApplicable.update(1.0, timestampNanos = 0L)
    fun observeNonAsserting() = nonAsserting.update(1.0, timestampNanos = 0L)

    fun snapshot(): ConflictAnalysisStats = ConflictAnalysisStats(
        notApplicable = notApplicable.read(),
        nonAsserting = nonAsserting.read(),
    )
}
