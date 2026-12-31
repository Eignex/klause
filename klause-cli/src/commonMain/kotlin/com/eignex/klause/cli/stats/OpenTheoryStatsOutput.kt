package com.eignex.klause.cli.stats

import com.eignex.klause.stats.SmtStats
import com.eignex.klause.stats.SolveStats

internal fun openTheoryStatPairs(stats: SolveStats, solveTimeMs: Long): List<Pair<String, String>> =
    with(stats.openTheory) {
        listOf(
            "openBoolDecisions" to "$openBoolDecisions",
            "openIntDecisions" to "$openIntDecisions",
            "openTheoryDecisions" to "$openTheoryDecisions",
            "openTheoryChecks" to "$openTheoryChecks",
            "openWork" to "$openWork",
        ) + with(stats.openTheoryClauses) {
            listOf(
                "openLearned" to "$learned",
                "openRelearned" to "$relearned",
                "openRestarts" to "$restarts",
                "openReductions" to "$reductions",
                "openDropped" to "$dropped",
                "openRetained" to "$retained",
                "openPeakRetained" to "$peakRetained",
                "openLearnedWatchVisits" to "$watchVisits",
                "openAssertingConflicts" to "$assertingConflicts",
                "openNonAssertingConflicts" to "$nonAssertingConflicts",
                "openReductionNs" to "$reductionNanos",
            ) + learning.map { (key, value) -> "shared" + key.replaceFirstChar { it.uppercase() } to "$value" }
        } + smtStatPairs(stats, solveTimeMs)
    }

private fun smtStatPairs(stats: SolveStats, solveTimeMs: Long): List<Pair<String, String>> = with(stats.smt) {
    if (this == SmtStats()) return emptyList()
    val out = ArrayList<Pair<String, String>>()
    out += "smtTheoryChecks" to "${stats.openTheory.openTheoryChecks}"
    if (solveTimeMs > 0L) {
        out += "smtTheoryChecksPerSec" to round4(stats.openTheory.openTheoryChecks / (solveTimeMs / 1000.0))
    }
    out += "smtSourceLpOperations" to "${sourceLp.operations}"
    out += "smtSourceLpModeledWork" to "${sourceLp.modeledWork}"
    out += "smtSourceLpModeledAllocation" to "${sourceLp.modeledAllocation}"
    out += "smtSourceLpActiveNs" to "${sourceLp.activeNs}"
    out += "smtSourceLpPreparationWork" to "${sourceLp.preparationWork}"
    out += "smtSourceLpFloatWork" to "${sourceLp.floatWork}"
    out += "smtSourceLpContinuationWork" to "${sourceLp.continuationWork}"
    out += "smtSourceLpRefinementWork" to "${sourceLp.refinementWork}"
    out += "smtSourceLpBoundCertificationWork" to "${sourceLp.boundCertificationWork}"
    out += "smtSourceLpConflictCertificationWork" to "${sourceLp.conflictCertificationWork}"
    completeSearchStages?.forEach { (key, count) ->
        out += "smtCompleteSearchStage_$key" to "$count"
    }
    return out
}
