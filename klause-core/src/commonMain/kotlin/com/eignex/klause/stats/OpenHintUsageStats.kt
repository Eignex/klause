package com.eignex.klause.stats

import com.eignex.klause.InternalKlauseApi
import com.eignex.util.numbers.saturatedAdd

/** Invocation-owned source hint usage; no observation supplies a fact, witness or verdict. */
data class OpenHintUsageStats(
    /** Openings with no component hint provider. */
    val noProvider: Long = 0,
    /** Completed source indexes. */
    val indexesAdmitted: Long = 0,
    /** Indexes declined at the source factor or primitive size boundary. */
    val sourceLimitDeclines: Long = 0,
    /** Indexes declined at their private storage boundary. */
    val storageDeclines: Long = 0,
    /** Indexes declined at their recognition visit boundary. */
    val visitDeclines: Long = 0,
    /** Indexes declined for a primitive outside the source Boolean coordinates. */
    val invalidPrimitiveDeclines: Long = 0,
    /** Indexes stopped by their opening owner. */
    val stoppedIndexes: Long = 0,
    /** Indexes whose producer threw before a completed outcome. */
    val abortedIndexes: Long = 0,
    /** Actual caller or deferred provider consultations at eligible Boolean splits. */
    val callerConsultations: Long = 0,
    /** Splits whose first polarity the caller provider selected. */
    val callerSelections: Long = 0,
    /** Component consultations after the caller supplied no preference. */
    val componentConsultations: Long = 0,
    /** Splits whose first polarity the component provider selected. */
    val componentSelections: Long = 0,
    /** Component selections over direct primitive source guards. */
    val primitiveSelections: Long = 0,
    /** Component selections over recognized source gates. */
    val gateSelections: Long = 0,
    /** Completed optional semantic-clause indexes. */
    val clauseIndexesAdmitted: Long = 0,
    /** Optional semantic-clause indexes declined without releasing forward hints. */
    val clauseIndexesDeclined: Long = 0,
    /** Two-hypothesis semantic-clause consultations at a live arithmetic point. */
    val clauseConsultations: Long = 0,
    /** Semantic comparisons that selected the first polarity. */
    val clauseSelections: Long = 0,
    /** Semantic consultations that produced no preference, including ties and resource declines. */
    val clauseDeclines: Long = 0,
    /** Consultations whose first live-point hook returned unavailable. */
    val earlyPointUnavailable: Long = 0,
    /** Selected variables absent from the forward primitive and gate domains. */
    val forwardUncovered: Long = 0,
    /** Actual primitive callbacks that returned no preference, before owner masking. */
    val primitiveProviderNone: Long = 0,
) {
    /** Merge events by saturating sum. */
    fun mergedWith(other: OpenHintUsageStats): OpenHintUsageStats = OpenHintUsageStats(
        noProvider = saturatedAdd(noProvider, other.noProvider),
        indexesAdmitted = saturatedAdd(indexesAdmitted, other.indexesAdmitted),
        sourceLimitDeclines = saturatedAdd(sourceLimitDeclines, other.sourceLimitDeclines),
        storageDeclines = saturatedAdd(storageDeclines, other.storageDeclines),
        visitDeclines = saturatedAdd(visitDeclines, other.visitDeclines),
        invalidPrimitiveDeclines = saturatedAdd(invalidPrimitiveDeclines, other.invalidPrimitiveDeclines),
        stoppedIndexes = saturatedAdd(stoppedIndexes, other.stoppedIndexes),
        abortedIndexes = saturatedAdd(abortedIndexes, other.abortedIndexes),
        callerConsultations = saturatedAdd(callerConsultations, other.callerConsultations),
        callerSelections = saturatedAdd(callerSelections, other.callerSelections),
        componentConsultations = saturatedAdd(componentConsultations, other.componentConsultations),
        componentSelections = saturatedAdd(componentSelections, other.componentSelections),
        primitiveSelections = saturatedAdd(primitiveSelections, other.primitiveSelections),
        gateSelections = saturatedAdd(gateSelections, other.gateSelections),
        clauseIndexesAdmitted = saturatedAdd(clauseIndexesAdmitted, other.clauseIndexesAdmitted),
        clauseIndexesDeclined = saturatedAdd(clauseIndexesDeclined, other.clauseIndexesDeclined),
        clauseConsultations = saturatedAdd(clauseConsultations, other.clauseConsultations),
        clauseSelections = saturatedAdd(clauseSelections, other.clauseSelections),
        clauseDeclines = saturatedAdd(clauseDeclines, other.clauseDeclines),
        earlyPointUnavailable = saturatedAdd(earlyPointUnavailable, other.earlyPointUnavailable),
        forwardUncovered = saturatedAdd(forwardUncovered, other.forwardUncovered),
        primitiveProviderNone = saturatedAdd(primitiveProviderNone, other.primitiveProviderNone),
    )
}

@InternalKlauseApi
class OpenHintUsageSink {
    private var noProvider = 0L
    private var abortedIndexes = 0L
    private var callerConsultations = 0L
    private var callerSelections = 0L
    private var componentConsultations = 0L
    private var componentSelections = 0L

    fun providerMissing() {
        noProvider += minOf(1L, Long.MAX_VALUE - noProvider)
    }
    fun indexAborted() {
        abortedIndexes += minOf(1L, Long.MAX_VALUE - abortedIndexes)
    }
    fun callerConsulted() {
        callerConsultations += minOf(1L, Long.MAX_VALUE - callerConsultations)
    }
    fun callerSelected() {
        callerSelections += minOf(1L, Long.MAX_VALUE - callerSelections)
    }
    fun componentConsulted() {
        componentConsultations += minOf(1L, Long.MAX_VALUE - componentConsultations)
    }
    fun componentSelected() {
        componentSelections += minOf(1L, Long.MAX_VALUE - componentSelections)
    }

    fun snapshot(): OpenHintUsageStats = OpenHintUsageStats(
        noProvider = noProvider,
        abortedIndexes = abortedIndexes,
        callerConsultations = callerConsultations,
        callerSelections = callerSelections,
        componentConsultations = componentConsultations,
        componentSelections = componentSelections,
    )
}
