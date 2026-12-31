package com.eignex.klause.cli.stats

import com.eignex.klause.stats.SmtStats
import com.eignex.klause.stats.SolveStats

internal fun StatPairs.addOpenTheoryStats(stats: SolveStats, solveTimeMs: Long) {
    val work = stats.openTheory
    this += "openBoolDecisions" to work.openBoolDecisions.toString()
    this += "openIntDecisions" to work.openIntDecisions.toString()
    this += "openTheoryDecisions" to work.openTheoryDecisions.toString()
    this += "openTheoryChecks" to work.openTheoryChecks.toString()
    this += "openWork" to work.openWork.toString()
    val clauses = stats.openTheoryClauses
    this += "openLearned" to clauses.learned.toString()
    this += "openRelearned" to clauses.relearned.toString()
    this += "openRestarts" to clauses.restarts.toString()
    this += "openReductions" to clauses.reductions.toString()
    this += "openDropped" to clauses.dropped.toString()
    this += "openRetained" to clauses.retained.toString()
    this += "openPeakRetained" to clauses.peakRetained.toString()
    this += "openLearnedWatchVisits" to clauses.watchVisits.toString()
    this += "openAssertingConflicts" to clauses.assertingConflicts.toString()
    this += "openNonAssertingConflicts" to clauses.nonAssertingConflicts.toString()
    this += "openReductionNs" to clauses.reductionNanos.toString()
    for ((key, value) in clauses.learning) this += "shared" + key.replaceFirstChar { it.uppercase() } to "$value"
    val smt = stats.smt
    if (smt == SmtStats()) return
    val sourceLp = smt.sourceLp
    this += "smtTheoryChecks" to "${work.openTheoryChecks}"
    if (solveTimeMs > 0L) {
        this += "smtTheoryChecksPerSec" to round4(work.openTheoryChecks / (solveTimeMs / 1000.0))
    }
    this += "smtSourceLpOperations" to "${sourceLp.operations}"
    this += "smtSourceLpModeledWork" to "${sourceLp.modeledWork}"
    this += "smtSourceLpModeledAllocation" to "${sourceLp.modeledAllocation}"
    this += "smtSourceLpActiveNs" to "${sourceLp.activeNs}"
    this += "smtSourceLpPreparationWork" to "${sourceLp.preparationWork}"
    this += "smtSourceLpFloatWork" to "${sourceLp.floatWork}"
    this += "smtSourceLpContinuationWork" to "${sourceLp.continuationWork}"
    this += "smtSourceLpRefinementWork" to "${sourceLp.refinementWork}"
    this += "smtSourceLpBoundCertificationWork" to "${sourceLp.boundCertificationWork}"
    this += "smtSourceLpConflictCertificationWork" to "${sourceLp.conflictCertificationWork}"
    smt.completeSearchStages?.forEach { (key, count) ->
        this += "smtCompleteSearchStage_$key" to "$count"
    }
}
