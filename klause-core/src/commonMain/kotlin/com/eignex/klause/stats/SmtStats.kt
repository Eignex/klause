package com.eignex.klause.stats

import com.eignex.klause.InternalKlauseApi

/** Source-adapter accounting. Phase counters have distinct units/scopes and must not be summed. */
data class SourceLpWorkStats(
    /** Nonrefundable admitted source-adapter operations. */
    val operations: Long = 0L,
    /** Conservative work reservations, not measured execution. */
    val modeledWork: Long = 0L,
    /** Conservative allocation reservations, not measured bytes or RSS. */
    val modeledAllocation: Long = 0L,
    /** Active adapter time, including nested solves and owner cleanup once. */
    val activeNs: Long = 0L,
    /** Charged source-owner preparation work, including sparse construction reservations. */
    val preparationWork: Long = 0L,
    /** Measured source float solve work, excluding preparation. */
    val floatWork: Long = 0L,
    /** Measured continuation invocation work. */
    val continuationWork: Long = 0L,
    /** Charged refinement work, including its preceding direct-stage charges; overlaps other counters. */
    val refinementWork: Long = 0L,
    /** Metered bound-only certificate work, excluding floating solving and source preparation. */
    val boundCertificationWork: Long = 0L,
    /** Metered Farkas certificate work, excluding floating solving and source lifting. */
    val conflictCertificationWork: Long = 0L,
) {
    /** Merge independent nonnegative deltas with saturating arithmetic. */
    fun mergedWith(other: SourceLpWorkStats): SourceLpWorkStats = SourceLpWorkStats(
        operations + minOf(other.operations, Long.MAX_VALUE - operations),
        modeledWork + minOf(other.modeledWork, Long.MAX_VALUE - modeledWork),
        modeledAllocation + minOf(other.modeledAllocation, Long.MAX_VALUE - modeledAllocation),
        activeNs + minOf(other.activeNs, Long.MAX_VALUE - activeNs),
        preparationWork + minOf(other.preparationWork, Long.MAX_VALUE - preparationWork),
        floatWork + minOf(other.floatWork, Long.MAX_VALUE - floatWork),
        continuationWork + minOf(other.continuationWork, Long.MAX_VALUE - continuationWork),
        refinementWork + minOf(other.refinementWork, Long.MAX_VALUE - refinementWork),
        boundCertificationWork + minOf(other.boundCertificationWork, Long.MAX_VALUE - boundCertificationWork),
        conflictCertificationWork + minOf(other.conflictCertificationWork, Long.MAX_VALUE - conflictCertificationWork),
    )
}

/** Exact-arithmetic telemetry for complete SMT theory routes. */
data class SmtStats(
    /** Common-engine source adapter counters. */
    val sourceLp: SourceLpWorkStats = SourceLpWorkStats(),
    /** Complete-traversal branch and mixed recovery stages; null until observed. */
    val completeSearchStages: Map<String, Long>? = null,
) {
    /** Combine independent solve slices. */
    fun mergedWith(other: SmtStats): SmtStats = SmtStats(
        sourceLp.mergedWith(other.sourceLp),
        when {
            completeSearchStages == null -> other.completeSearchStages
            other.completeSearchStages == null -> completeSearchStages
            else -> mergeCounts(completeSearchStages, other.completeSearchStages)
        },
    )
}

// Scoped to one top-level open-theory request.
@InternalKlauseApi
class SmtStatsSink {
    private var sourceLp = SourceLpWorkStats()

    fun observeSourceLp(delta: SourceLpWorkStats) {
        sourceLp = sourceLp.mergedWith(delta)
    }

    fun snapshot(): SmtStats = SmtStats(sourceLp)
}
