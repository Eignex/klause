package com.eignex.klause.propagation

import com.eignex.klause.solver.search.LearnedKind
import com.eignex.klause.solver.search.LearnedLifecycle
import com.eignex.klause.solver.search.LearnedPolicyRows
import com.eignex.util.collections.IntArrayList

// Every learned constraint is stored as a `Propagator`, so clauses and PB constraints share the policy columns
// and forgetting machinery. Registration, lookup and pruning live in `ClauseDb.kt`.
internal class LearnedClauseDb(
    // Gates binary-resolution minimization. Never decremented on forgetting, which only costs a no-op pass.
    var binaryClauseCount: Int,
    reserveRows: Boolean = true,
    rowOwner: PropagationState? = null,
) : LearnedRowPolicy(LearnedPolicyRows(GENERAL_COLUMNS, objectColumns = true, reserveRows), LearnedLifecycle()) {
    val store = GeneralLearnedRows(rows)
    val pendingAttach = IntArrayList()
    internal var permanentArithmeticCount = 0
    internal var nonClauseCount = 0
    internal var watchCleanupLiteral = 0
    internal var watchCleanupIndex = 0
    internal var sweptRetirements = 0
    internal var sweepingRetirements = -1
    internal var deferredWatchTrimWork = 0L
    internal var deferredWatchTrimScratch = 0L
    private var capAllocationCharged = false
    internal var integerRows: LearnedIntegerRows? = null

    init {
        if (reserveRows) rowOwner?.let { it.preparationIndexWork += rows.preparationWork }
    }

    // One bit per slot mirrors the retired stage, so the propagation path tests retirement without reading the row
    // page. Bits at or past `size` stay clear: retirement sets one below it, and compaction clears the set and marks
    // only the retired survivors.
    private var retiredBits = EMPTY_RETIRED_BITS

    internal val retiredBitWords: Long get() = retiredBits.size.toLong()

    internal fun retiredBit(index: Int): Boolean {
        val word = index ushr 6
        return word < retiredBits.size && retiredBits[word] and (1L shl index) != 0L
    }

    internal fun markRetiredBit(index: Int) {
        val word = index ushr 6
        if (word >= retiredBits.size) retiredBits = retiredBits.copyOf(maxOf(word + 1, retiredBits.size * 2))
        retiredBits[word] = retiredBits[word] or (1L shl index)
    }

    // Compaction re-marks only the retired survivors, so the bitmap restarts empty instead of keeping its high-water
    // words; a store that shrank releases them.
    internal fun clearRetiredBits() {
        retiredBits = EMPTY_RETIRED_BITS
    }

    internal fun trackCapObject(index: Int, isPermanent: Boolean, kind: LearnedKind = LearnedKind.Clause): Long {
        var work = 1L
        if (!capAllocationCharged) {
            work++
            capAllocationCharged = true
        }
        if (!isPermanent) return work + addCapCandidate(index)
        if (kind == LearnedKind.Clause) permanentClauseCount++ else permanentArithmeticCount++
        return work
    }

    override fun resetCapIndex(): Long {
        permanentArithmeticCount = 0
        nonClauseCount = 0
        watchCleanupLiteral = 0
        watchCleanupIndex = 0
        sweptRetirements = 0
        sweepingRetirements = -1
        deferredWatchTrimWork = 0L
        deferredWatchTrimScratch = 0L
        return super.resetCapIndex()
    }

    override fun retire(index: Int, kind: LearnedKind) {
        super.retire(index, kind)
        markRetiredBit(index)
        if (kind != LearnedKind.Clause) nonClauseCount--
    }

    override fun capWindowStatistics(): Map<String, Long> = if (capCalls == 0L) emptyMap() else {
        super.capWindowStatistics() + mapOf(
            "learnedCapGeneralBackend" to 1L,
            "learnedCapFloorDefers" to 0L,
            "learnedCapPermanentArithmetic" to permanentArithmeticCount.toLong(),
            "learnedCapNonClauseFloor" to 0L,
            "learnedCapActiveArithmetic" to nonClauseCount.toLong(),
        )
    }

    private companion object {
        const val GENERAL_COLUMNS = 6
        val EMPTY_RETIRED_BITS = LongArray(0)
    }
}

// Permanent clauses added incrementally to a persistent session's model (such as core-guided totalizers).
internal const val INCREMENTAL_MODEL_ORIGIN = -4
