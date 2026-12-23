package com.eignex.klause.propagation

import com.eignex.klause.factor.bool.ClausePropagator
import com.eignex.klause.factor.bool.WatchedPseudoBooleanPropagator
import com.eignex.klause.util.StopPolling
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.storage.borrowBackingArray

internal enum class ReclamationStatus { WITHIN_LIMIT, RECLAIMED, PROTECTED_FLOOR, DEFERRED, CANCELLED }

internal enum class LearnedSweep { Done, Advanced, Stalled }

internal data class LearnedReclamation(
    val status: ReclamationStatus,
    val beforeBytes: Long? = null,
    val afterBytes: Long? = null,
    val protectedBytes: Long? = null,
    val work: Long = 0L,
    val protectedLimitExceeded: Boolean = false,
    val continuationPending: Boolean = false,
)

internal class ReclamationPreparation(
    private val maxWork: Long,
    private val maxScratchBytes: Long,
    private val cancelled: () -> Boolean,
    private val charge: (Long) -> Unit,
) {
    var work = 0L
        private set
    var atomicUnits = 0L
        private set
    private var scratch = 0L
    var progressed = false
        private set

    fun advanced() {
        progressed = true
    }
    val remainingWork: Long get() = maxWork - work

    fun supports(units: Long, scratchBytes: Long): Boolean = units <= maxWork && scratchBytes <= maxScratchBytes

    fun supportsAtomic(units: Long, actualWork: Long, scratchBytes: Long): Boolean =
        actualWork < maxWork && units <= (maxWork - actualWork - 1L) / ATOMIC_PRICE && scratchBytes <= maxScratchBytes

    fun visit(units: Long = 1L, scratchBytes: Long = 0L) {
        if (!tryVisit(units, scratchBytes)) throw Deferred()
    }

    fun tryVisit(units: Long, scratchBytes: Long = 0L): Boolean {
        if (cancelled() || units > maxWork - work || scratchBytes > maxScratchBytes - scratch) return false
        charge(units)
        work += units
        scratch += scratchBytes
        return true
    }

    fun atomic(units: Long, scratchBytes: Long = 0L) {
        visit()
        if (units > (maxWork - work - atomicUnits) / ATOMIC_PRICE ||
            scratchBytes > maxScratchBytes - scratch) throw Deferred()
        atomicUnits += units * ATOMIC_PRICE
        scratch += scratchBytes
    }

    fun ready() {
        if (cancelled() || atomicUnits > maxWork - work) throw Deferred()
    }

    class Deferred : RuntimeException()

    private companion object {
        const val ATOMIC_PRICE = 32L
    }
}

// Cleanup polls before every bounded mutation, a few work units apart. A short window keeps every poll; a long
// one reads its token once per interval, so the deadline clocks stay off the cost of each step and a request
// is still observed within that many steps.
internal class CleanupCancellation(private val polling: StopPolling? = null, private val token: () ->
Boolean) : () -> Boolean {
    private var polls = 0
    private var requested = false

    override fun invoke(): Boolean {
        if (requested) return true
        val shared = polling
        if (shared != null) {
            if (!shared.due(1)) return false
        } else {
            val poll = polls++
            if (poll >= INTERVAL && poll and (INTERVAL - 1) != 0) return false
        }
        requested = token()
        return requested
    }

    private companion object {
        const val INTERVAL = 64
    }
}

internal fun <T> PropagationState.withLearnedOwnershipBudget(budget: ReclamationPreparation, operation: () -> T): T {
    nativeEngine?.let { return it.withOwnershipBudget(budget, operation) }
    return operation()
}

internal fun PropagationState.sweepRetiredLearnedMemory(budget: ReclamationPreparation): Boolean {
    return try {
        if (nativeEngine?.sweepRetiredMetadata(budget) == false) return false
        nativeEngine?.sweepRetiredWatches(budget)
        sweepRetiredGeneralIntegerRows(budget)
        sweepRetiredGeneralMetadata(budget)
        if (nativeEngine == null && learned.retiredCount > 0) trimLearnedCandidates(learned.capCandidates, budget)
        if (!incremental && nativeEngine == null) initializedWatches?.pos?.releaseReservations(budget)
        sweepRetiredGeneralWatches(budget)
        generalPbRows?.sweepRetiredWatches(budget)
        true
    } catch (_: ReclamationPreparation.Deferred) {
        false
    }
}

internal fun PropagationState.prepareReclamation(
    budget: ReclamationPreparation,
    keep: (Int, Int) -> Boolean,
): BooleanArray {
    val count = nativeEngine?.count ?: learned.size
    budget.visit(scratchBytes = count.toLong() * 29L + baseFactorCount.toLong() * Long.SIZE_BYTES)
    budget.atomic(baseFactorCount.toLong())
    budget.atomic(count.toLong() * 16L)
    if (selectedRetirements.hasRequests) budget.atomic(selectedRetirements.remapWork)
    nativeEngine?.prepareReclamationStorage(budget)
    val retained = BooleanArray(count)
    collectLearnedReferences(retained) { budget.visit() }
    budget.atomic(booleanReasons.scanWork + intMinReason.size + intMaxReason.size + undo.size * 3L)
    nativeEngine?.prepareReclamation(budget, retained, keep)?.let { return retained }
    for (i in 0 until count) {
        budget.visit()
        val kept = i != expiredSubtreeIntegerRowIndex && !learned.retiredOf(i) &&
            (learned.store[i, GeneralLearnedRows.PERMANENT] == 1 || keep(i, learned.store[i, GeneralLearnedRows.LBD]))
        retained[i] = retained[i] || i <= objectiveCutoffIndex || kept
    }
    budget.atomic(factorQueue.size.toLong() * 3L + atoms.dirtyFactors.size * 3L + learned.pendingAttach.size,
        (factorQueue.size.toLong() + atoms.dirtyFactors.size) * Int.SIZE_BYTES)
    watches.prepareStagedRemap(budget)
    budget.atomic(watches.pos.primitiveCapacityBytes,
        (watches.pos.primitiveCapacityBytes + watches.pos.referenceCapacity * Long.SIZE_BYTES) * 2L)
    val positions = watches.pos.size.toLong()
    budget.atomic(minOf(positions * positions, positions * POSITION_REBUILD_PUT_WORK + baseFactorCount + 1L))
    for (lists in listOf(watches.byLit.asList(), watches.blockersByLit.asList(), atoms.watchersByLit,
        atoms.blockersByLit)) {
        for (list in lists) {
            budget.visit()
            budget.atomic(
                1L + (list?.borrowBackingArray()?.size ?: 0),
                (list?.borrowBackingArray()?.size?.toLong() ?: 0L) * 8L,
            )
        }
    }
    if (intEvents.overflow != null) {
        intEvents.overflow?.let { overflow ->
            val keys = overflow.size.toLong()
            budget.atomic(overflow.primitiveCapacityBytes + minOf(keys * keys, keys * OVERFLOW_KEY_REMAP_WORK + 16L),
                overflow.primitiveCapacityBytes * 2L + overflow.referenceCapacity.toLong() * Long.SIZE_BYTES * 2L)
            overflow.forEach({ budget.visit(it) }) { _, posting ->
                val capacity = posting.capacity.toLong()
                val columns = if (posting.advisorCapacity > 0) 3L else 1L
                budget.atomic(capacity * columns, capacity * Int.SIZE_BYTES * columns)
            }
        }
    }
    learned.store.prepareRemap(budget)
    generalPbRows?.prepareRemap(budget)
    budget.atomic(learned.retiredBitWords)
    for (column in listOf(learned.units, learned.pendingAttach, learned.capCandidates)) {
        budget.atomic(
            column.borrowBackingArray().size.toLong(),
            column.borrowBackingArray().size.toLong() * Int.SIZE_BYTES,
        )
    }
    arithmeticLearningTrace?.let { trace ->
        val entries = trace.reclamationEntries.toLong()
        budget.atomic(entries * (entries + 16L), entries * 128L)
    }
    budget.ready()
    return retained
}

internal fun PropagationState.ownLearned(sample: com.eignex.klause.util.SharingMemoryObservation,
    index: Int, protected: Boolean) {
    val prop = learned.store[index]
    fun ints(value: IntArray?) {
        if (value != null) sample.owned(value, value.size.toLong() * Int.SIZE_BYTES, protected)
    }
    fun longs(value: LongArray) {
        sample.owned(value, value.size.toLong() * Long.SIZE_BYTES, protected)
    }
    ints(prop.boolVars)
    ints(prop.intVars)
    ints(prop.initialBoolWatchers)
    ints(prop.initialBoolWatcherBlockers)
    ints(prop.initialIntEventWatches)
    when (prop) {
        is ClausePropagator -> ints(prop.literals)
        is WatchedPseudoBooleanPropagator -> {
            ints(prop.literals)
            longs(prop.weights)
        }
        is LearnedExactPbPropagator -> prop.sharingMemory(sample, protected)
        is ObjectiveCutoffPropagator -> prop.sharingMemory(sample, protected)
        is LearnedIntegerPropagator -> {
            sample.owned(prop, Int.SIZE_BYTES + 2L * Byte.SIZE_BYTES, protected)
            // The direction index links each retained row to its bucket and same-hash neighbours.
            sample.ownedReferences(prop, 4L, protected)
            ints(prop.row.variables)
            prop.row.sharingMemory(sample, protected)
            prop.compact?.let { longs(it.coeffs) }
            prop.activity?.sharingMemory(sample, protected)
        }
    }
    ints(learned.store.payload(index) as? IntArray)
}

internal val IntArrayList.learnedTrimmingWork: Long
    get() = if (borrowBackingArray().size > size.coerceAtLeast(1)) 5L + size.coerceAtLeast(1) * 2L else 0L

internal fun trimLearnedCandidates(candidates: IntArrayList, budget: ReclamationPreparation) {
    val count = candidates.size.coerceAtLeast(1).toLong()
    val work = candidates.learnedTrimmingWork
    val scratch = count * Int.SIZE_BYTES
    if (work == 0L || !budget.supports(work, scratch)) return
    budget.visit(work, scratch)
    budget.visit(0L)
    candidates.trim()
    budget.advanced()
}

// Rebuilding the Boolean watch position index puts every entry once, so its charge grows linearly; the square of the
// index size is the smaller reserve only for small indexes. A put costs 4, its row at most 9 to allocate, a
// directory path at most 18 for each of the 8 nibble levels of an Int factor id, and an entry past a factor's first two
// literals at most 6 plus one AVL insertion of 16 * (46 + 2) + 32. The base row table costs `baseFactorCount + 1` once.
private const val POSITION_REBUILD_PUT_WORK = 4L + 9L + 18L * 8L + 6L + 16L * 48L + 32L

// Remapping one int-event overflow key re-inserts it into a crit-bit tree over non-negative Int keys: at most 32 levels
// down, 31 back up and a 16-unit node, plus the key's own unit. Each posting's entries are funded with the posting.
private const val OVERFLOW_KEY_REMAP_WORK = 1L + 32L + 31L + 16L
