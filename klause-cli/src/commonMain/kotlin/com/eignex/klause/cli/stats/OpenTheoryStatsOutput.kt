package com.eignex.klause.cli.stats

import com.eignex.klause.solver.result.OpenHintUsageStats
import com.eignex.klause.solver.result.SmtStats
import com.eignex.klause.solver.result.SolveStats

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
        } + with(stats.openHints) {
            if (draws == 0L) {
                emptyList()
            } else {
                listOf(
                    "openHintDraws" to "$draws",
                    "openHintProduced" to "$produced",
                    "openHintVars" to "$hintedVars",
                    "openHintSteered" to "$steeredSplits",
                    "openHintMoves" to "$moves",
                )
            }
        } + openHintUsageStatPairs(stats) + smtStatPairs(stats, solveTimeMs)
    }

private fun smtStatPairs(stats: SolveStats, solveTimeMs: Long): List<Pair<String, String>> = with(stats.smt) {
    if (this == SmtStats()) return emptyList()
    val out = ArrayList<Pair<String, String>>()
    out += continuationStatPairs("smt", continuation)
    out += "smtTheoryChecks" to "${stats.openTheory.openTheoryChecks}"
    if (solveTimeMs > 0L) {
        out += "smtTheoryChecksPerSec" to round4(stats.openTheory.openTheoryChecks / (solveTimeMs / 1000.0))
    }
    out += "smtConflicts" to "$conflicts"
    out += "smtExplainedConflicts" to "$explainedConflicts"
    out += "smtUnexplainedConflicts" to "$unexplainedConflicts"
    out += "smtConflictLiterals" to "$conflictLiterals"
    if (explainedConflicts > 0L) {
        out += "smtLiteralsPerExplainedConflict" to round4(
            conflictLiterals.toDouble() / explainedConflicts,
        )
    }
    out += "smtReductionRequests" to "$reductionRequests"
    out += "smtReductionCacheHits" to "$reductionCacheHits"
    out += "smtReductionAccepted" to "$reductionAccepted"
    out += "smtReductionDeclined" to "$reductionDeclined"
    out += "smtReductionMs" to round4(reductionNs / 1_000_000.0)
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
    out += "smtRealGraphOpenings" to "$realGraphOpenings"
    out += "smtGraphPointHintCaptures" to "$graphPointHintCaptures"
    out += "smtLpPointHintCaptures" to "$lpPointHintCaptures"
    out += "smtDefaultGraphHintReleases" to "$defaultGraphHintReleases"
    completeSearchBooleanVariables?.let { out += "smtCompleteSearchBooleanVariables" to "$it" }
    completeSearchMinUnassignedBooleans?.let { out += "smtCompleteSearchMinUnassignedBooleans" to "$it" }
    completeSearchLinearChecks?.let { out += "smtCompleteSearchLinearChecks" to "$it" }
    completeSearchLinearPoints?.let { out += "smtCompleteSearchLinearPoints" to "$it" }
    completeSearchLinearOutcomes?.forEach { (key, count) ->
        out += "smtCompleteSearchLinearOutcome_$key" to "$count"
    }
    completeSearchStages?.forEach { (key, count) ->
        out += "smtCompleteSearchStage_$key" to "$count"
    }
    out += "smtWitnessCandidates" to "$witnessCandidates"
    out += "smtWitnessAccepted" to "$witnessAccepted"
    out += "smtStrictWitnessCandidates" to "$strictWitnessCandidates"
    out += "smtStrictWitnessAccepted" to "$strictWitnessAccepted"
    out += "smtWideWitnessCandidates" to "$wideWitnessCandidates"
    out += "smtWideWitnessAccepted" to "$wideWitnessAccepted"
    if (witnessCandidates > 0L) {
        out += "smtWitnessAcceptance" to round4(
            witnessAccepted.toDouble() / witnessCandidates,
        )
    }
    if (strictWitnessCandidates > 0L) {
        out += "smtStrictWitnessAcceptance" to round4(
            strictWitnessAccepted.toDouble() / strictWitnessCandidates,
        )
    }
    if (wideWitnessCandidates > 0L) {
        out += "smtWideWitnessAcceptance" to round4(
            wideWitnessAccepted.toDouble() / wideWitnessCandidates,
        )
    }
    return out
}

internal fun openHintUsageStatPairs(stats: SolveStats): List<Pair<String, String>> = with(stats.openHints.usage) {
    if (this == OpenHintUsageStats()) return emptyList()
    listOf(
        "openHintNoProvider" to "$noProvider",
        "openHintIndexAdmitted" to "$indexesAdmitted",
        "openHintIndexSourceLimit" to "$sourceLimitDeclines",
        "openHintIndexStorageLimit" to "$storageDeclines",
        "openHintIndexVisitLimit" to "$visitDeclines",
        "openHintIndexInvalidPrimitive" to "$invalidPrimitiveDeclines",
        "openHintIndexStopped" to "$stoppedIndexes",
        "openHintIndexAborted" to "$abortedIndexes",
        "openHintCallerConsulted" to "$callerConsultations",
        "openHintCallerSelected" to "$callerSelections",
        "openHintComponentConsulted" to "$componentConsultations",
        "openHintComponentSelected" to "$componentSelections",
        "openHintPrimitiveSelected" to "$primitiveSelections",
        "openHintGateSelected" to "$gateSelections",
        "openHintClauseIndexAdmitted" to "$clauseIndexesAdmitted",
        "openHintClauseIndexDeclined" to "$clauseIndexesDeclined",
        "openHintClauseConsulted" to "$clauseConsultations",
        "openHintClauseSelected" to "$clauseSelections",
        "openHintClauseDeclined" to "$clauseDeclines",
        "openHintEarlyPointUnavailable" to "$earlyPointUnavailable",
        "openHintForwardUncovered" to "$forwardUncovered",
        "openHintPrimitiveProviderNone" to "$primitiveProviderNone",
    ) + listOfNotNull(
        sourceBooleansMax?.let { "openHintSourceBooleansMax" to "$it" },
        sourceClausesMax?.let { "openHintSourceClausesMax" to "$it" },
        sourcePrimitiveEntriesMax?.let { "openHintSourcePrimitiveEntriesMax" to "$it" },
        rawClausesMax?.let { "openHintRawClausesMax" to "$it" },
        rawLiteralsMax?.let { "openHintRawLiteralsMax" to "$it" },
        rawIncidencesMax?.let { "openHintRawIncidencesMax" to "$it" },
        rawVariablesMax?.let { "openHintRawVariablesMax" to "$it" },
        rawLedgerDebits?.let { "openHintRawLedgerDebits" to "$it" },
    )
}
