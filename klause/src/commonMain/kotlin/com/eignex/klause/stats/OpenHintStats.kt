package com.eignex.klause.stats

import com.eignex.util.numbers.saturatedAdd

/**
 * What the unverified Boolean hints of one open-model solve produced, cost, and steered.
 *
 * A hint only reorders branches, so none of this bears on the verdict. Propagation may fix every hinted
 * column before a split reaches it, so [produced] and [steeredSplits] can differ.
 */
data class OpenHintStats(
    /** Hint draws attempted, at most one per request. */
    val draws: Long = 0,
    /** Draws that reached a proposal. */
    val produced: Long = 0,
    /** Source Boolean columns the proposals cover. */
    val hintedVars: Long = 0,
    /** Splits whose first branch a hint selected, including ones matching the default order. */
    val steeredSplits: Long = 0,
    /** Local-search moves the draws spent. */
    val moves: Long = 0,
    /** Bounded source-index and branch-consultation observations, independent of hint draws. */
    val usage: OpenHintUsageStats = OpenHintUsageStats(),
) {
    /** Combine counters from independent solve slices. */
    fun mergedWith(other: OpenHintStats): OpenHintStats = OpenHintStats(
        draws = draws + other.draws,
        produced = produced + other.produced,
        hintedVars = hintedVars + other.hintedVars,
        steeredSplits = steeredSplits + other.steeredSplits,
        moves = moves + other.moves,
        usage = usage.mergedWith(other.usage),
    )
}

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

internal enum class HintIndexOutcome {
    NO_PROVIDER,
    ADMITTED,
    SOURCE_LIMIT,
    STORAGE,
    VISITS,
    INVALID_PRIMITIVE,
    STOPPED,
    ABORTED,
}

internal class OpenHintUsageSink {
    private val indexes = LongArray(HintIndexOutcome.entries.size)
    private var callerConsultations = 0L
    private var callerSelections = 0L
    private var componentConsultations = 0L
    private var componentSelections = 0L
    private var primitiveSelections = 0L
    private var gateSelections = 0L

    fun index(outcome: HintIndexOutcome) {
        val before = indexes[outcome.ordinal]
        indexes[outcome.ordinal] = before + minOf(1L, Long.MAX_VALUE - before)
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
    fun componentSelected(primitive: Boolean?, gate: Boolean) {
        componentSelections += minOf(1L, Long.MAX_VALUE - componentSelections)
        if (primitive == true) primitiveSelections += minOf(1L, Long.MAX_VALUE - primitiveSelections)
        if (gate) gateSelections += minOf(1L, Long.MAX_VALUE - gateSelections)
    }

    fun snapshot(): OpenHintUsageStats = OpenHintUsageStats(
        noProvider = indexes[HintIndexOutcome.NO_PROVIDER.ordinal],
        indexesAdmitted = indexes[HintIndexOutcome.ADMITTED.ordinal],
        sourceLimitDeclines = indexes[HintIndexOutcome.SOURCE_LIMIT.ordinal],
        storageDeclines = indexes[HintIndexOutcome.STORAGE.ordinal],
        visitDeclines = indexes[HintIndexOutcome.VISITS.ordinal],
        invalidPrimitiveDeclines = indexes[HintIndexOutcome.INVALID_PRIMITIVE.ordinal],
        stoppedIndexes = indexes[HintIndexOutcome.STOPPED.ordinal],
        abortedIndexes = indexes[HintIndexOutcome.ABORTED.ordinal],
        callerConsultations = callerConsultations,
        callerSelections = callerSelections,
        componentConsultations = componentConsultations,
        componentSelections = componentSelections,
        primitiveSelections = primitiveSelections,
        gateSelections = gateSelections,
    )
}
