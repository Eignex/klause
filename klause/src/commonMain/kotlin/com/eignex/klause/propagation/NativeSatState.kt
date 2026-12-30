package com.eignex.klause.propagation

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Lit
import com.eignex.klause.solver.search.LearnedKind
import com.eignex.klause.solver.search.LearnedStage
import com.eignex.klause.util.COLUMN_PROMOTION_MAX_BYTES
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.OriginCounts
import com.eignex.klause.util.StopPolling
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet
import com.eignex.util.collections.storage.borrowBackingArray

// Two-watched-literal BCP (Moskewicz et al., "Chaff: engineering an efficient SAT solver", DAC 2001,
// https://doi.org/10.1145/378239.379017) for pure-Boolean problems. A trail-pointer literal sweep
// avoids factor dispatch and order-literal atoms; the trail, pin machinery and `ConflictAnalyzer` stay shared.
// Watches belong to the session and may drift across backtracking. Base literals are borrowed from the problem.
internal class NativeSatState(
    private val state: PropagationState,
    preparedPositions: NativeBaseWatchPositions? = null,
    preparedSeed: NativeWatchSeed? = null,
) {

    private val baseFactors = state.problem.factors
    private val baseCount = baseFactors.size
    private val baseClauseLits: Array<IntArray>? =
        if (state.assignments.denseTruth != null && baseCount in 1..(COLUMN_PROMOTION_MAX_BYTES / Int.SIZE_BYTES)) {
            Array(baseCount) { (baseFactors[it] as? Clause)?.literals ?: emptyIntArray() }
        } else null
    private val boolTruth = checkNotNull(state.assignments.nativeTruth)
    private val reasons = state.booleanReasons
    private val sourceOnly = (preparedSeed != null).also { check(it == (preparedPositions != null)) }

    private fun litTrue(lit: Int): Boolean {
        state.work++
        return boolTruth[Lit.variable(lit)].toInt() == 2 - (lit and 1)
    }

    private fun litFalse(lit: Int): Boolean {
        state.work++
        return boolTruth[Lit.variable(lit)].toInt() == 1 + (lit and 1)
    }

    // Learned handles remain stable while each payload can release independently of other rows.
    private val learnedPayloads = NativeLearnedPayloads(state)
    private var learnedCount = 0
    private var permanentCount = 0
    private var incrementalClauseCount = 0
    private var retiredCount = 0
    private val capCandidates = IntArrayList(1)
    private val capRanking = LearnedCapRanking(capCandidates)
    private var capCalls = 0L
    private var capWork = 0L
    private var capVisits = 0L
    internal val capWindowPending: Boolean get() = capRanking.hasPending
    internal val capPasses: Long get() = capRanking.passes
    internal val capTraversalVisits: Long get() = capVisits
    internal val capContinuationCursor: Long get() = capRanking.continuationCursor
    internal val capContinuationHeap: Long get() = capRanking.continuationHeap
    internal val capContinuationOperation: Long get() = capRanking.continuationOperation
    private var capBoundaryDefers = 0L
    private var capPreparationDefers = 0L
    private var capPendingReplayCalls = 0L

    // Native mirror of LearnedClauseDb's forgetting and three-tier columns.
    private val metadata = NativeLearnedMetadata()
    private val learnedUnits = IntArrayList()
    private var unitsPending = false
    private var hasNonRootUnits = false
    internal val hasPendingUnits: Boolean get() = unitsPending
    private val rechecks = IntArrayList()
    private var recheckHead = 0
    private var mismatchedLevelLearnedPins = 0

    val importUses = OriginCounts()

    private val watchPos = preparedPositions ?: NativeBaseWatchPositions(baseFactors)
    private val watchSeed = preparedSeed ?: state.projection.nativeWatchSeed()
    private val watches = NativeWatchLists(watchSeed)
    private var watchTransitionsSuppressed = false

    internal fun <T> withoutWatchTransitions(operation: () -> T): T {
        val previous = watchTransitionsSuppressed
        watchTransitionsSuppressed = true
        return try {
            operation()
        } finally {
            watchTransitionsSuppressed = previous
        }
    }

    // A suspended pin still owns its PB sweep. Undo and mixed-lane rewinds replace the head and discard
    // the partial scan. Only indices survive a pause, since the backing arrays can change between calls.
    private class WatchResume(
        val index: Int,
        val trim: Boolean = false,
        val cleanupRead: Int = -1,
        val remaining: Int = 0,
    )

    private var resume: WatchResume? = null
    private var watchVisits = 0
    var bcpHead = 0
        set(value) {
            resume = null
            field = value
        }

    private fun watchPollDue(polling: StopPolling?, units: Int): Boolean {
        if (polling != null) return polling.due(units)
        watchVisits += units
        if (watchVisits <= NATIVE_CANCEL_POLL_MASK) return false
        watchVisits = 0
        return true
    }

    private fun pauseWatch(cursor: WatchResume): Boolean {
        resume = cursor
        state.runCancelled = true
        return false
    }

    // A minimization's incumbent cutoff, held for the session once installed; it runs whenever BCP drains.
    internal var objectiveCutoff: NativeObjectiveCutoff? = null

    // Learned pseudo-Boolean rows, allocated lazily on the first PB admission so pure-clause sessions pay nothing.
    internal var pbRows: NativePbRows? = null

    private var retiredRootSources: IntHashSet? = null

    private fun isRetired(handle: Int): Boolean = if (handle < baseCount) {
        retiredRootSources?.contains(handle) == true
    } else retiredOf(handle - baseCount)

    fun retireRootSource(factor: Int) {
        check(factor in 0 until baseCount)
        val retired = retiredRootSources ?: IntHashSet().also { retiredRootSources = it }
        retired.add(factor)
        val literals = (baseFactors[factor] as Clause).literals
        if (literals.size < 2) return
        watches.markRootSourceRetired(literals[watchPos[factor, 0, literals.size]])
        watches.markRootSourceRetired(literals[watchPos[factor, 1, literals.size]])
    }

    private var initialized = false
    private var pendingConflict = false

    init {
        state.preparationIndexWork += metadata.preparationWork
        state.preparationIndexWork += learnedPayloads.preparationWork
        // Opening is charged for its logical model-sized setup even when a sibling built the seed.
        state.preparationIndexWork += 2L + watchSeed.populatedLiterals
        if (!sourceOnly) state.work += watchSeed.postingCount
    }

    private fun baseLitsOf(h: Int): IntArray = baseClauseLits?.get(h) ?: (baseFactors[h] as Clause).literals

    private fun clauseLen(h: Int): Int =
        if (h < baseCount) baseLitsOf(h).size else learnedPayloads.length(h - baseCount)

    private fun litOf(h: Int, k: Int): Int =
        if (h < baseCount) baseLitsOf(h)[k] else learnedPayloads.literalAt(h - baseCount, k)

    internal fun hasClauseAntecedent(h: Int): Boolean = clauseLen(h) > 1

    private val clauseSlice = ReasonSlice()

    internal fun fillClauseSlice(h: Int, out: ReasonSlice): Boolean {
        if (h < baseCount) return out.cover(baseLitsOf(h))
        val index = h - baseCount
        val page = learnedPayloads.pageOrNull(index) ?: return false
        val slot = index and NativeLearnedPayloads.PAGE_MASK
        val len = if (slot < page.lengths.size) page.lengths[slot] else 0
        if (len == 0) return false
        val start = page.offsets[slot]
        return out.cover(page.slab, start, start + len)
    }

    internal fun fillAntecedentSlice(h: Int, out: ReasonSlice): Boolean =
        fillClauseSlice(h, out) && out.end - out.start > 1

    internal fun antecedentsForVar(h: Int, variable: Int): IntArray? {
        val slice = clauseSlice
        if (!fillClauseSlice(h, slice)) return null
        return antecedentsExceptVar(slice.data, slice.start, slice.end - slice.start, variable)
    }

    internal fun clauseLitsCopy(h: Int): IntArray = clauseLits(h)

    private fun setWatchPosition(h: Int, slot: Int, position: Int) {
        metadata[h - baseCount, NativeLearnedMetadata.WATCH_FIRST + slot] = position
    }

    private var watchCleanupLiteral = 0
    private var watchCleanupIndex = 0
    private var watchCleanupScan = 0
    private val watchCleanupReadIndex: Int
        get() = if (watchCleanupScan < 0) watchCleanupScan.inv() else watchCleanupScan

    // An inactive epoch encodes the completed retirement count without retaining another cursor.
    private var watchCleanupEpoch = -1

    // The retirement count when the scan of the current list began.
    private var watchCleanupListEpoch = 0

    private var retiredMetadataCount = 0

    internal fun sweepRetiredMetadata(budget: ReclamationPreparation): Boolean {
        if (metadata.hasEmptyReservation) {
            budget.fund(12L, 16L)
            metadata.releaseEmptyReservation()
            budget.advanced()
        }
        while (metadata.hasRetiredRows) {
            if (!budget.tryVisit(20L, 16L)) return false
            budget.visit(0L)
            metadata.releaseRetired()
            retiredMetadataCount--
            budget.advanced()
        }
        metadata.sweepDirectory(budget)
        learnedPayloads.sweepDirectory(budget)
        if (retiredCount > 0) trimLearnedCandidates(capCandidates, budget)
        return true
    }

    private fun enqueueRetiredMetadata(index: Int) {
        metadata.enqueueRetired(index)
        retiredMetadataCount++
    }

    private fun addWatch(lit: Int, handle: Int, blocker: Int, pendingWork: Long = -1L, binary: Boolean = false) {
        val available = if (pendingWork >= 0L) availableWatchWork(pendingWork) else -1L
        state.work += watches.append(lit, packNativeWatch(handle, blocker, binary), available)
    }

    private fun availableWatchWork(pendingWork: Long = 0L): Long {
        if (!state.nativeSat || !state.undoLogging ||
            watchTransitionsSuppressed || state.finiteMaintenanceActive
        ) return -1L
        val remaining = state.workLimit - state.work
        return if (pendingWork <= remaining) remaining - pendingWork else -1L
    }

    private fun cleanupScanAfterRemoval(lit: Int, index: Int, remaining: Int): Int {
        if (lit != watchCleanupLiteral) return watchCleanupScan
        return if (watchCleanupScan < 0 || (index < remaining && index < watchCleanupReadIndex)) {
            minOf(watchCleanupIndex, index)
        } else minOf(watchCleanupReadIndex, remaining)
    }

    private fun watchRemovalWork(lit: Int, index: Int): Long =
        watches.removalWork(lit) + 4L + watches.prefixWriteWork(lit, index) +
            if (cleanupScanAfterRemoval(lit, index, watches.size(lit) - 1) != watchCleanupScan) 1L else 0L

    private fun removeWatchAt(lit: Int, idx: Int) {
        val scan = cleanupScanAfterRemoval(lit, idx, watches.size(lit) - 1)
        watches[lit, idx] = watches[lit, watches.size(lit) - 1]
        watches.removeLast(lit)
        if (lit == watchCleanupLiteral && idx < watchCleanupIndex) watchCleanupIndex = idx
        if (scan != watchCleanupScan) watchCleanupScan = scan
    }

    // Live postings keep their order, so the sweep that follows meets them as it would without the retired ones.
    private fun dropRetiredPostings(lit: Int, cancellation: ExecutionControl, polling: StopPolling?): Int {
        val pollable = cancellation !== ExecutionControl.Never
        val cursor = resume?.takeIf { it.cleanupRead >= 0 }
        var write = cursor?.index ?: 0
        var size = watches.size(lit)
        if (lit == watchCleanupLiteral) {
            watchCleanupIndex = 0
            watchCleanupScan = 0
        }
        var read = cursor?.cleanupRead ?: 0
        var pollLeft = NATIVE_WATCH_POLL_STRIDE
        while (read < size) {
            state.work++
            val entry = watches[lit, read]
            if (!isRetired(entry.toInt() and Int.MAX_VALUE)) {
                if (write != read) {
                    // A rewind may abandon this scan. Leave each live posting present exactly once.
                    state.work += 3L + watches.prefixWriteWork(lit, write) + watches.prefixWriteWork(lit, read)
                    val retired = watches[lit, write]
                    watches[lit, write] = entry
                    watches[lit, read] = retired
                }
                write++
            }
            read++
            if (pollable && read < size && --pollLeft == 0) {
                pollLeft = NATIVE_WATCH_POLL_STRIDE
                if (watchPollDue(polling, NATIVE_WATCH_POLL_STRIDE) && cancellation()) {
                    pauseWatch(WatchResume(write, cleanupRead = read))
                    return -1
                }
            }
        }
        while (size > write) {
            state.work += watches.removalWork(lit)
            watches.removeLast(lit)
            size--
            if (pollable && size > write && --pollLeft == 0) {
                pollLeft = NATIVE_WATCH_POLL_STRIDE
                if (watchPollDue(polling, NATIVE_WATCH_POLL_STRIDE) && cancellation()) {
                    pauseWatch(WatchResume(write, cleanupRead = size))
                    return -1
                }
            }
        }
        state.work += 3L
        watches.clearRetired(lit)
        return write
    }

    private fun flagRetiredPostings(index: Int) {
        val page = learnedPayloads.pageFor(index)
        val slot = index and NativeLearnedPayloads.PAGE_MASK
        val start = page.offsets[slot]
        val slab = page.slab
        watches.markLearnedRetired(slab[start + metadata[index, NativeLearnedMetadata.WATCH_FIRST]])
        watches.markLearnedRetired(slab[start + metadata[index, NativeLearnedMetadata.WATCH_SECOND]])
    }

    internal fun sweepRetiredWatches(budget: ReclamationPreparation) {
        if (retiredCount == 0) return
        if (watchCleanupEpoch < 0) {
            if (watchCleanupEpoch.inv() == retiredCount) return
            budget.fund(4L)
            watchCleanupEpoch = retiredCount
        }
        while (watchCleanupLiteral < watches.literalCount) {
            budget.fund(4L)
            val lit = watchCleanupLiteral
            val holdsRetired = watches.holdsLearnedRetired(lit)
            if (watchCleanupIndex == 0 && watchCleanupScan == 0) watchCleanupListEpoch = retiredCount
            if (!holdsRetired || watchCleanupIndex >= watches.size(lit)) {
                // A row retired since the scan began may own a posting before the cursor, so the flag stays for the
                // sweep that row starts.
                val clear = holdsRetired && watchCleanupListEpoch == retiredCount
                budget.fund((if (watchCleanupScan == 0) 0L else 1L) + (if (clear) 1L else 0L))
                if (clear) watches.clearLearnedRetired(lit)
                watchCleanupLiteral++
                watchCleanupIndex = 0
                watchCleanupScan = 0
            } else if (watchCleanupReadIndex > watchCleanupIndex) {
                advanceWatchCleanup(lit, budget)
            } else if (watchPostingRetired(watches[lit, watchCleanupIndex])) {
                budget.fund(1L)
                watchCleanupScan = watchCleanupIndex + 1
            } else watchCleanupIndex++
            budget.advanced()
        }
        budget.fund(4L)
        watchCleanupEpoch = watchCleanupEpoch.inv()
        watchCleanupLiteral = 0
        watchCleanupIndex = 0
        watchCleanupScan = 0
    }

    private fun watchPostingRetired(entry: Long): Boolean {
        val h = entry.toInt() and Int.MAX_VALUE
        return h >= baseCount && retiredOf(h - baseCount)
    }

    private fun advanceWatchCleanup(lit: Int, budget: ReclamationPreparation) {
        val read = watchCleanupReadIndex
        val size = watches.size(lit)
        if (read >= size) {
            val last = size - 1
            removeWatchCleanupTail(last, budget)
            return
        }
        if (watchCleanupScan >= 0) {
            checkWatchCleanupTail(lit, budget)
            return
        }
        budget.visit(1L)
        val entry = watches[lit, read]
        if (watchPostingRetired(entry)) {
            budget.fund(1L)
            watchCleanupScan = if (read + 1 == size) read + 1 else (read + 1).inv()
        } else {
            budget.fund(
                4L + watches.prefixWriteWork(lit, watchCleanupIndex) + watches.prefixWriteWork(lit, read),
                watches.prefixWriteScratchBytes(lit, watchCleanupIndex) + watches.prefixWriteScratchBytes(lit, read),
            )
            val retired = watches[lit, watchCleanupIndex]
            watches[lit, watchCleanupIndex] = entry
            watches[lit, read] = retired
            watchCleanupIndex++
            watchCleanupScan = if (read + 1 == size) read + 1 else (read + 1).inv()
        }
    }

    private fun checkWatchCleanupTail(lit: Int, budget: ReclamationPreparation) {
        val last = watches.size(lit) - 1
        budget.visit(1L)
        if (watchPostingRetired(watches[lit, last])) {
            removeWatchCleanupTail(last, budget)
        } else {
            budget.fund(1L)
            // A complemented scan retains the checked live tail while filling this hole.
            watchCleanupScan = watchCleanupScan.inv()
        }
    }

    private fun removeWatchCleanupTail(last: Int, budget: ReclamationPreparation) {
        val lit = watchCleanupLiteral
        val scratch = watches.removalScratchBytes(lit)
        budget.fund(watchRemovalWork(lit, last) + if (scratch == 0L) 0L else 1L, scratch)
        removeWatchAt(lit, last)
    }

    private fun clauseLits(h: Int): IntArray =
        if (h < baseCount) (baseFactors[h] as Clause).literals.copyOf() else learnedPayloads[h - baseCount]

    private fun recordConflict(h: Int) {
        state.conflictSeedFactors.add(h)
        if (h >= baseCount && originOf(h - baseCount) == RETAINED_QUERY_ORIGIN) markUsed(h)
        // The general analyzer can use the original factor as an arithmetic seed.
        state.nativeCutoffConflict = false
        state.nativeConflictPbRow = -1
        state.nativeConflictReason = null
        if (sourceOnly) {
            state.nativeConflictClause = -1
            state.currentFactor = h
        } else {
            state.nativeConflictClause = h
        }
        val slice = clauseSlice
        state.conflictLevels = if (fillClauseSlice(h, slice)) {
            state.distinctLevels(slice.end - slice.start) {
                reasons.levelAt(Lit.variable(slice.data[slice.start + it]))
            }
        } else {
            emptyIntArray()
        }
    }

    internal fun growBoolVars(newBoolVars: Int) {
        watches.growLiterals(newBoolVars * 2)
        pbRows?.growLiterals(newBoolVars * 2)
    }

    // Adds a permanent model clause (such as a core relaxation or totalizer clause) at root without counting
    // it as a learned clause against the learned-clause cap or lifecycle telemetry.
    internal fun addIncrementalClause(lits: IntArray): Int {
        check(!sourceOnly)
        val h = appendLearned(lits, lbd = 1, permanent = true, origin = INCREMENTAL_MODEL_ORIGIN, ownedLiterals = false)
        incrementalClauseCount++
        metadata[h - baseCount, NativeLearnedMetadata.STAGES] =
            metadata[h - baseCount, NativeLearnedMetadata.STAGES] or 1
        if (lits.size == 2) state.learned.binaryClauseCount++
        attachClause(h, lits)
        return h
    }

    // Fires once against the current assignment: pins the sole non-false literal, flags a conflict when every
    // literal is false, else installs watches.
    fun addLearned(
        lits: IntArray,
        lbd: Int,
        permanent: Boolean,
        origin: Int = OWN_ORIGIN,
        ownedLiterals: Boolean = false,
    ): Int {
        check(!sourceOnly)
        state.learned.lifecycle.note(LearnedKind.Clause, LearnedStage.Constructed)
        val h = appendLearned(lits, lbd, permanent, origin, ownedLiterals)
        state.learned.lifecycle.note(LearnedKind.Clause, LearnedStage.Admitted)
        state.learned.lifecycle.note(LearnedKind.Clause, LearnedStage.Asserted)
        attachClause(h, lits)
        return h
    }

    private fun attachClause(h: Int, lits: IntArray) {
        val len = lits.size
        if (len == 1) {
            learnedUnits.add(h)
            val unitLit = lits[0]
            if (litFalse(unitLit)) {
                hasNonRootUnits = true
                recordConflict(h)
                pendingConflict = true
            } else if (!litTrue(unitLit)) {
                if (!pinUnit(h, unitLit, falseWatchLevel = state.levelToDecisionVar.size)) {
                    hasNonRootUnits = true
                    pendingConflict = true
                } else if (reasons.levelAt(Lit.variable(unitLit)) > 0) {
                    hasNonRootUnits = true
                }
            } else if (reasons.levelAt(Lit.variable(unitLit)) > 0) {
                hasNonRootUnits = true
            }
            return
        }
        var w0 = -1
        var w1 = -1
        for (k in 0 until len) {
            if (!litFalse(lits[k])) {
                if (w0 < 0) {
                    w0 = k
                } else {
                    w1 = k
                    break
                }
            }
        }
        val binary = len == 2
        if (w0 < 0) {
            val first = highestLevelLiteral(h)
            val second = highestLevelLiteral(h, first)
            setWatchPosition(h, 0, first)
            setWatchPosition(h, 1, second)
            addWatch(lits[first], h, lits[second], binary = binary)
            addWatch(lits[second], h, lits[first], binary = binary)
            recordConflict(h)
            pendingConflict = true
            return
        }
        val second = if (w1 >= 0) {
            w1
        } else {
            highestLevelLiteral(h, w0)
        }
        setWatchPosition(h, 0, w0)
        setWatchPosition(h, 1, second)
        addWatch(lits[w0], h, lits[second], binary = binary)
        addWatch(lits[second], h, lits[w0], binary = binary)
        if (w1 < 0) {
            val secondLevel = reasons.levelAt(Lit.variable(lits[second]))
            val wasUnassigned = binary && !state.boolAssignedAt(Lit.variable(lits[w0]))
            if (!pinUnit(h, lits[w0], secondLevel)) {
                pendingConflict = true // exactly one open literal — assert it
            } else if (wasUnassigned) {
                reasons.recordBinaryAntecedent(Lit.variable(lits[w0]), lits[second])
            }
        }
    }

    fun addLearnedPb(
        weights: LongArray,
        literals: IntArray,
        degree: Long,
        lbd: Int,
        permanent: Boolean,
        origin: Int = OWN_ORIGIN,
    ): Int {
        check(!sourceOnly)
        return pbFactorOf(ensurePbRows().addRow(weights, literals, degree, lbd, permanent, origin, bcpHead))
    }

    fun addLearnedPb(
        weights: Array<com.eignex.util.numbers.BigInt>,
        literals: IntArray,
        degree: com.eignex.util.numbers.BigInt,
        lbd: Int,
        permanent: Boolean,
        origin: Int = OWN_ORIGIN,
    ): Int {
        check(!sourceOnly)
        return pbFactorOf(ensurePbRows().addRow(weights, literals, degree, lbd, permanent, origin, bcpHead))
    }

    private fun ensurePbRows(): NativePbRows = pbRows ?: NativePbRows(state).also {
        state.enableBoolPositionTracking()
        if (bindingFloor >= 0) it.beginBindingScope()
        pbRows = it
    }

    // A row that conflicts on admission comes back as its inverted id.
    private fun pbFactorOf(admission: Int): Int {
        if (admission < 0) pendingConflict = true
        return NativePbRows.NATIVE_PB_FACTOR_BASE - if (admission < 0) admission.inv() else admission
    }

    // A false watch must retract with the deepest premise: otherwise a backjump can leave it false
    // while an unwatched premise becomes open, and assigning that premise again misses a unit.
    private fun highestLevelLiteral(h: Int, excluded: Int = -1): Int {
        var best = -1
        var level = -1
        for (k in 0 until clauseLen(h)) {
            if (k == excluded) continue
            val candidate = reasons.levelAt(Lit.variable(litOf(h, k)))
            if (best < 0 || candidate > level) {
                best = k
                level = candidate
            }
        }
        return best
    }

    private fun appendLearned(
        lits: IntArray, lbd: Int, permanent: Boolean, origin: Int, ownedLiterals: Boolean,
    ): Int {
        val i = learnedCount
        state.work += learnedPayloads.admissionWork(lits.size)
        learnedPayloads.add(lits)
        state.checkBindingCurrent()
        state.work += metadata.admissionWork
        check(state.nextLearnedAdmissionKey < Long.MAX_VALUE)
        metadata.add(lbd, permanent, origin, state.nextLearnedAdmissionKey++)
        state.work++
        if (i == 0) state.work++
        if (permanent) {
            permanentCount++
        } else {
            if (capCandidates.size == capCandidates.borrowBackingArray().size) state.work += capCandidates.size * 3L
            capCandidates.add(i)
        }
        state.work += 2L
        learnedCount++
        return baseCount + i
    }

    val count: Int get() = learnedCount
    val activeCount: Int get() = learnedCount - retiredCount
    internal val incrementalCount: Int get() = incrementalClauseCount
    internal val isQuiescentAtRoot: Boolean
        get() = !pendingConflict && bcpHead == state.boolPinOrder.size && !state.runCancelled
    fun pbOverCap(cap: Int): Boolean = pbRows?.overCap(cap) == true
    fun reducePb(cap: Int, tiered: Boolean, glue: Int, mid: Int, retiredPerMille: Int = 0): Int =
        pbRows?.reduce(cap, tiered, glue, mid, retiredPerMille) ?: 0
    fun retiredOf(i: Int): Boolean = metadata[i, NativeLearnedMetadata.STAGES] and RETIRED != 0
    fun lbdOf(i: Int): Int = metadata[i, NativeLearnedMetadata.LBD]
    fun updateLbdIfBetter(fid: Int, newLbd: Int) {
        val i = fid - baseCount
        if (i !in 0 until learnedCount || retiredOf(i)) return
        val oldLbd = metadata[i, NativeLearnedMetadata.LBD]
        if (newLbd >= oldLbd) return
        metadata[i, NativeLearnedMetadata.LBD] = newLbd
        val key = metadata.admission(i)
        if (key < state.exportedLearnedAdmissions) state.lbdImprovedAdmissions.add(key)
    }
    fun permanentOf(i: Int): Boolean = metadata[i, NativeLearnedMetadata.PERMANENT] == 1
    fun originOf(i: Int): Int = metadata[i, NativeLearnedMetadata.ORIGIN]
    fun admissionKeyOf(i: Int): Long = metadata.admission(i)
    fun tierOf(i: Int): ClauseTier = ClauseTier.entries[metadata[i, NativeLearnedMetadata.TIER]]
    fun setTierOf(i: Int, tier: ClauseTier) {
        if (retiredOf(i)) return
        metadata[i, NativeLearnedMetadata.TIER] = tier.ordinal
    }
    fun usedOf(i: Int): Boolean = metadata[i, NativeLearnedMetadata.STAGES] and RECENT_USED != 0
    fun clearUsed(i: Int) {
        if (retiredOf(i)) return
        metadata[i, NativeLearnedMetadata.STAGES] = metadata[i, NativeLearnedMetadata.STAGES] and RECENT_USED.inv()
    }

    internal fun <T> withOwnershipBudget(budget: ReclamationPreparation, operation: () -> T): T =
        learnedPayloads.usingBudget(budget, operation)

    internal fun maintainCapWindow(
        cap: Int,
        maxWork: Long,
        maxScratchBytes: Long,
        cancelled: () -> Boolean,
        canDrop: (Int) -> Boolean,
        keep: (Int) -> Boolean,
        retiredPerMille: Int = 0,
    ): Int {
        capCalls++
        if (unitsPending || recheckHead < rechecks.size) capPendingReplayCalls++
        if (maxScratchBytes < 64L || !initialized || pendingConflict ||
            bcpHead != state.boolPinOrder.size || state.runCancelled
        ) {
            capBoundaryDefers++
            return 0
        }
        val before = retiredCount
        val budget = ReclamationPreparation(maxWork, maxScratchBytes, cancelled) {
            state.work += it
            capWork += it
        }
        try {
            budget.visit(0L, 64L)
            val completed = withOwnershipBudget(budget) {
                capRanking.advance(
                    cap,
                    permanentCount - incrementalClauseCount,
                    budget,
                    capPolicy(budget, canDrop, keep),
                    retiredPerMille,
                )
            }
            if (completed) state.learnedCapPassAdmissions = state.nextLearnedAdmissionKey else capPreparationDefers++
        } catch (_: ReclamationPreparation.Deferred) {
            capPreparationDefers++
            // Heap steps and pending retirement keep their handles across roots.
        }
        return retiredCount - before
    }

    private fun capPolicy(
        budget: ReclamationPreparation,
        mayDrop: (Int) -> Boolean,
        retain: (Int) -> Boolean,
    ): LearnedCapPolicy = object : LearnedCapPolicy {
        override fun alive(index: Int): Boolean = !retiredOf(index)
        private var prepared = -1
        private var protected = false
        override fun lbd(index: Int): Int = metadata[index, NativeLearnedMetadata.LBD]
        override fun keep(index: Int): Boolean {
            val retained = retain(index)
            return retained || protected
        }
        override fun visited() {
            capVisits++
        }
        override fun prepare(index: Int): Boolean {
            // A payload-directory miss charges this attempt before the policy debit.
            val length = literalCountOf(index)
            if (!budget.tryVisit(CAP_ROW_POLICY_WORK + 8L)) return false
            budget.visit(0L)
            protected = capProtected(index, length)
            prepared = index
            return true
        }
        override fun retire(index: Int): Boolean {
            if (!mayDrop(index)) return false
            val pinned = if (index == prepared) protected else {
                val length = literalCountOf(index)
                budget.fund(8L)
                capProtected(index, length)
            }
            if (pinned) return false
            budget.fund(24L)
            retireStoredRow(index)
            return true
        }
    }

    // A unit is a root fact, a permanent row is promised to outlive every pass, and a row that is the reason of a trail
    // fact may still be walked by conflict analysis, so none of them retires whatever its rank.
    private fun capProtected(index: Int, length: Int): Boolean =
        length <= 1 || metadata[index, NativeLearnedMetadata.STAGES] and 2 != 0 ||
            metadata[index, NativeLearnedMetadata.BOOL_REASONS] > 0

    internal fun noteBoolReason(factor: Int, delta: Int) {
        if (NativePbRows.isNativePbFactor(factor)) {
            pbRows?.noteBoolReason(NativePbRows.rowIdOfFactor(factor), delta)
            return
        }
        val index = factor - baseCount
        if (index !in 0 until learnedCount) return
        state.work += 2L
        val count = metadata[index, NativeLearnedMetadata.BOOL_REASONS] + delta
        check(count >= 0)
        metadata[index, NativeLearnedMetadata.BOOL_REASONS] = count
    }

    internal fun retireSelectedLearnedClause(index: Int, budget: ReclamationPreparation): LearnedRetirementResult =
        withOwnershipBudget(budget) { retireSelected(index, budget) }

    private fun retireSelected(index: Int, budget: ReclamationPreparation): LearnedRetirementResult {
        if (!initialized || pendingConflict || bcpHead != state.boolPinOrder.size || state.runCancelled) {
            return LearnedRetirementResult(LearnedRetirementStatus.Deferred)
        }
        if (index !in 0 until learnedCount) return LearnedRetirementResult(LearnedRetirementStatus.AlreadyGone,
            payloadReleased = true, physicalReleased = true)
        if (retiredOf(index)) return LearnedRetirementResult(LearnedRetirementStatus.AlreadyGone,
            payloadReleased = true)
        budget.visit(16L)
        if (metadata[index, NativeLearnedMetadata.PERMANENT] == 1 || literalCountOf(index) <= 1 ||
            metadata[index, NativeLearnedMetadata.BOOL_REASONS] > 0 ||
            metadata[index, NativeLearnedMetadata.STAGES] and 2 != 0
        ) return LearnedRetirementResult(LearnedRetirementStatus.ProtectedFloor)
        retireRow(index, budget)
        return LearnedRetirementResult(LearnedRetirementStatus.Retired, payloadReleased = true)
    }

    private fun retireStoredRow(index: Int) {
        flagRetiredPostings(index)
        learnedPayloads.release(index)
        val stages = metadata[index, NativeLearnedMetadata.STAGES]
        if (stages and MISMATCHED_LEVEL_PIN != 0) mismatchedLevelLearnedPins--
        metadata[index, NativeLearnedMetadata.STAGES] = (stages and MISMATCHED_LEVEL_PIN.inv()) or RETIRED
        state.learned.lifecycle.note(LearnedKind.Clause, LearnedStage.Retired)
        retiredCount++
        enqueueRetiredMetadata(index)
    }

    private fun retireRow(index: Int, budget: ReclamationPreparation) {
        budget.fund(40L)
        retireStoredRow(index)
        capRanking.invalidateRetiredHandles()
    }

    // Learned index of the first row admitted under the binding in force, or -1 outside one. [forget] keeps it on the
    // first surviving row admitted under the binding.
    private var bindingFloor = -1

    internal fun beginBindingScope() {
        check(bindingFloor < 0)
        bindingFloor = learnedCount
        pbRows?.beginBindingScope()
    }

    // Retires every own derivation admitted under the binding, units and rows awaiting a recheck included. The caller
    // has retracted every level at which one of them could be a reason.
    internal fun endBindingScope() {
        val floor = bindingFloor
        if (floor < 0) return
        bindingFloor = -1
        pbRows?.endBindingScope()
        val budget = ReclamationPreparation(Long.MAX_VALUE, Long.MAX_VALUE, { false }) { state.work += it }
        var units = false
        withOwnershipBudget(budget) {
            var index = learnedCount - 1
            while (index >= floor) {
                state.work++
                if (!retiredOf(index) && metadata[index, NativeLearnedMetadata.PERMANENT] == 0 &&
                    metadata[index, NativeLearnedMetadata.ORIGIN] == OWN_ORIGIN
                ) {
                    check(metadata[index, NativeLearnedMetadata.BOOL_REASONS] == 0)
                    if (literalCountOf(index) == 1) units = true
                    retireRow(index, budget)
                }
                index--
            }
        }
        if (units) {
            var kept = 0
            for (i in 0 until learnedUnits.size) {
                state.work++
                if (!isRetired(learnedUnits[i])) learnedUnits[kept++] = learnedUnits[i]
            }
            learnedUnits.truncateTo(kept)
        }
        var pending = 0
        for (i in recheckHead until rechecks.size) {
            state.work++
            if (!isRetired(rechecks[i])) rechecks[pending++] = rechecks[i]
        }
        rechecks.truncateTo(pending)
        recheckHead = 0
        hasNonRootUnits = learnedUnits.size > 0
        unitsPending = hasNonRootUnits
    }

    internal fun capWindowStatistics(): Map<String, Long> = buildMap {
        if (capCalls != 0L) {
            put("learnedCapNativeBackend", 1L)
            put("learnedMetadataPendingRows", retiredMetadataCount.toLong())
            put("learnedCapCalls", capCalls)
            put("learnedCapWork", capWork)
            put("learnedCapVisits", capVisits)
            put("learnedCapBoundaryDefers", capBoundaryDefers)
            put("learnedCapPreparationDefers", capPreparationDefers)
            put("learnedCapPendingReplayCalls", capPendingReplayCalls)
            put("learnedCapRankedPasses", capRanking.passes)
            put("learnedCapPermanentClauses", permanentCount.toLong())
            put("learnedCapRetainedSlots", learnedCount.toLong())
            put("learnedCapRetiredSlots", retiredCount.toLong())
            put("learnedCapActiveClauses", activeCount.toLong())
        }
        if (watches.materializationWork != 0L) {
            put("watchPostingMaterializationWork", watches.materializationWork)
            put("watchPostingPromotions", watches.promotedLists)
            put("watchPostingRestorations", watches.restoredLists)
            put("watchPostingTrims", watches.trimmedLists)
        }
    }

    fun literalsOf(i: Int): IntArray = clauseLits(baseCount + i)

    fun literalCountOf(i: Int): Int = clauseLen(baseCount + i)

    fun literalOf(i: Int, k: Int): Int = litOf(baseCount + i, k)

    fun variableOf(i: Int, k: Int): Int = Lit.variable(litOf(baseCount + i, k))

    fun forEachBinaryPartner(lit: Int, action: (Int) -> Unit) {
        for (i in 0 until watches.size(lit)) {
            state.work++
            val entry = watches[lit, i]
            val raw = entry.toInt()
            if (raw >= 0) continue
            if (isRetired(raw and Int.MAX_VALUE)) continue
            action((entry ushr 32).toInt())
        }
    }

    // Drives three-tier promotion.
    fun markUsed(fid: Int) {
        if (NativePbRows.isNativePbFactor(fid)) {
            pbRows?.markUsed(NativePbRows.rowIdOfFactor(fid))
            return
        }
        val i = fid - baseCount
        if (i !in 0 until learnedCount) return
        if (metadata[i, NativeLearnedMetadata.STAGES] and 1 == 0) {
            metadata[i, NativeLearnedMetadata.STAGES] = metadata[i, NativeLearnedMetadata.STAGES] or 1
            state.work += 3L
            if (metadata[i, NativeLearnedMetadata.ORIGIN] == RETAINED_QUERY_ORIGIN) {
                state.learned.retainedQueryUses++
            }
            state.learned.lifecycle.note(LearnedKind.Clause, LearnedStage.Consumed)
        }
        if (!usedOf(i)) {
            importUses.note(metadata[i, NativeLearnedMetadata.ORIGIN])
        }
        metadata[i, NativeLearnedMetadata.STAGES] = metadata[i, NativeLearnedMetadata.STAGES] or RECENT_USED
    }

    internal fun prepareReclamationStorage(budget: ReclamationPreparation) {
        learnedPayloads.prepareRemap(budget)
        metadata.prepareRemap(budget)
        budget.atomic(1L)
        for (column in listOf(learnedUnits, rechecks, capCandidates)) budget.atomicCopy(column)
        watches.prepareReclamationStorage(budget)
    }

    internal fun prepareReclamation(
        budget: ReclamationPreparation,
        retained: BooleanArray,
        keep: (Int, Int) -> Boolean,
    ) = withOwnershipBudget(budget) { prepareRetained(budget, retained, keep) }

    private fun prepareRetained(
        budget: ReclamationPreparation,
        retained: BooleanArray,
        keep: (Int, Int) -> Boolean,
    ) {
        for (i in 0 until learnedCount) {
            budget.visit()
            retained[i] = retained[i] || (!retiredOf(i) &&
                (metadata[i, NativeLearnedMetadata.PERMANENT] == 1 || keep(i, metadata[i, NativeLearnedMetadata.LBD])))
        }
        for (i in recheckHead until rechecks.size) {
            budget.visit()
            val index = rechecks[i] - baseCount
            if (!retiredOf(index) && metadata[index, NativeLearnedMetadata.STAGES] and 1 == 0) retained[index] = true
        }
        learnedPayloads.prepareRetainedRemap(budget, retained)
        budget.ready()
    }

    fun forget(retained: BooleanArray) {
        // old learned index -> new learned index, or -1 if dropped.
        val remap = IntArray(learnedCount)
        state.work += learnedCount
        var survivors = 0
        var retiredSurvivors = false
        var floorSurvivors = -1
        for (i in 0 until learnedCount) {
            state.work++
            if (i == bindingFloor) floorSurvivors = survivors
            remap[i] = if (retained[i]) survivors++ else -1
            if (retained[i] && retiredOf(i)) retiredSurvivors = true
        }
        if (survivors == learnedCount) return
        if (bindingFloor >= learnedCount) floorSurvivors = survivors
        if (bindingFloor >= 0) bindingFloor = floorSurvivors
        state.work += state.selectedRetirements.remapWork
        state.selectedRetirements.remap(remap)

        for (i in 0 until learnedCount) {
            if (remap[i] < 0) {
                state.work += 8L
                if (!retiredOf(i)) state.learned.lifecycle.note(LearnedKind.Clause, LearnedStage.Retired)
                state.work += 24L
                learnedPayloads.release(i)
            }
        }
        reasons.remapNativeFactors(remap, baseCount) { state.work++ }
        var queued = 0
        for (i in recheckHead until rechecks.size) {
            state.work++
            val next = remap[rechecks[i] - baseCount]
            if (next >= 0) rechecks[queued++] = baseCount + next
        }
        rechecks.truncateTo(queued)
        recheckHead = 0

        for (lit in 0 until watches.literalCount) {
            state.work++
            val size = watches.size(lit)
            if (size == 0) continue
            state.work++
            if (retiredSurvivors) watches.markLearnedRetired(lit)
            var w = 0
            for (r in 0 until size) {
                state.work++
                val entry = watches[lit, r]
                val raw = entry.toInt()
                val binary = raw < 0
                val h = raw and Int.MAX_VALUE
                val newH = if (h < baseCount) h else remap[h - baseCount].let { if (it < 0) -1 else baseCount + it }
                if (newH < 0) continue
                if (w != r || newH != h) {
                    state.work += watches.prefixWriteWork(lit, w)
                    watches[lit, w] = packNativeWatch(newH, (entry ushr 32).toInt(), binary)
                }
                w++
            }
            state.work += watches.truncationWork(lit, w)
            watches.truncateTo(lit, w)
        }

        watchCleanupLiteral = 0
        watchCleanupIndex = 0
        watchCleanupScan = 0
        watchCleanupEpoch = -1

        // A survivor's destination precedes its source, so moving references cannot overwrite unread rows.
        permanentCount = 0
        incrementalClauseCount = 0
        retiredCount = 0
        mismatchedLevelLearnedPins = 0
        state.work += metadata.resetRetirements()
        retiredMetadataCount = 0
        capCandidates.clear()
        capRanking.reset()
        for (i in 0 until learnedCount) {
            state.work++
            val target = remap[i]
            if (target < 0) continue
            state.work += learnedPayloads.move(i, target)
            state.work += metadata.move(i, target)
            if (metadata[target, NativeLearnedMetadata.STAGES] and MISMATCHED_LEVEL_PIN != 0) {
                mismatchedLevelLearnedPins++
            }
            if (metadata[target, NativeLearnedMetadata.PERMANENT] == 1) {
                permanentCount++
                if (metadata[target, NativeLearnedMetadata.ORIGIN] == INCREMENTAL_MODEL_ORIGIN) {
                    incrementalClauseCount++
                }
            }
            if (retiredOf(target)) {
                retiredCount++
                state.work += 8L
                enqueueRetiredMetadata(target)
            } else if (metadata[target, NativeLearnedMetadata.PERMANENT] == 0) {
                state.work++
                capCandidates.add(target)
            }
        }
        state.work += metadata.truncateTo(survivors)
        state.work += learnedPayloads.trimTo(survivors)
        learnedCount = survivors
        learnedUnits.clear()
        for (i in 0 until learnedCount) {
            state.work++
            if (!retiredOf(i) && clauseLen(baseCount + i) == 1) learnedUnits.add(baseCount + i)
        }
        hasNonRootUnits = learnedUnits.size > 0
        for (column in listOf(learnedUnits, rechecks, capCandidates)) {
            state.work += column.learnedTrimmingWork
            column.trim()
        }
    }

    private fun pinUnit(h: Int, unitLit: Int, falseWatchLevel: Int): Boolean {
        state.currentFactor = h
        val curLevel = state.levelToDecisionVar.size
        state.currentLevel = curLevel
        if (!state.pinLit(unitLit, null)) {
            recordConflict(h)
            return false
        }
        if (h >= baseCount && falseWatchLevel < curLevel) {
            val index = h - baseCount
            val stages = metadata[index, NativeLearnedMetadata.STAGES]
            if (stages and MISMATCHED_LEVEL_PIN == 0) {
                metadata[index, NativeLearnedMetadata.STAGES] = stages or MISMATCHED_LEVEL_PIN
                mismatchedLevelLearnedPins++
            }
        }
        return true
    }

    internal fun onRootPinRetracted(fid: Int) {
        if (learnedUnits.size > 0) hasNonRootUnits = true
        val index = fid - baseCount
        if (index !in 0 until learnedCount || retiredOf(index)) return
        val stages = metadata[index, NativeLearnedMetadata.STAGES]
        if (stages and 2 != 0) return
        metadata[index, NativeLearnedMetadata.STAGES] = stages or 2
        rechecks.add(fid)
    }

    fun onRetraction() {
        if (hasNonRootUnits) unitsPending = true
        pendingConflict = false
        objectiveCutoff?.retract()
        pbRows?.onRetraction(state.boolPinOrder.size, state.levelToDecisionVar.size)
    }

    fun recheckAfterUndo(fid: Int) {
        if (NativePbRows.isNativePbFactor(fid)) {
            pbRows?.recheckAfterUndo(NativePbRows.rowIdOfFactor(fid))
            return
        }
        // Standard 2WL pins carry both watched literals at the same decision level, so retracting the forced
        // literal always retracts its false watch too. Only an out-of-order learned assertion whose false watch
        // sat at a strictly shallower level can survive retraction as an unqueued unit.
        if (mismatchedLevelLearnedPins == 0) return
        val index = fid - baseCount
        if (index !in 0 until learnedCount || retiredOf(index)) return
        val stages = metadata[index, NativeLearnedMetadata.STAGES]
        if (stages and MISMATCHED_LEVEL_PIN == 0) return
        mismatchedLevelLearnedPins--
        val cleared = stages and MISMATCHED_LEVEL_PIN.inv()
        if (cleared and 2 != 0) {
            metadata[index, NativeLearnedMetadata.STAGES] = cleared
            return
        }
        metadata[index, NativeLearnedMetadata.STAGES] = cleared or 2
        rechecks.add(fid)
    }

    private fun recheck(cancellation: ExecutionControl): Boolean {
        if (recheckHead >= rechecks.size) return true
        val pollable = cancellation !== ExecutionControl.Never
        val polling = cancellation.stopPolling
        var checked = 0
        while (recheckHead < rechecks.size) {
            val due = polling?.due(1) ?: ( (checked++ and NATIVE_CANCEL_POLL_MASK) == 0)
            if (pollable && due && cancellation()) {
                state.runCancelled = true
                return false
            }
            val h = rechecks[recheckHead]
            var unitLit = 0
            var open = 0
            var maxFalseLevel = 0
            val len = clauseLen(h)
            for (k in 0 until len) {
                state.work++
                val lit = litOf(h, k)
                if (litTrue(lit)) {
                    open = 2
                    break
                }
                if (!litFalse(lit)) {
                    unitLit = lit
                    if (++open == 2) break
                } else {
                    val lvl = reasons.levelAt(Lit.variable(lit))
                    if (lvl > maxFalseLevel) maxFalseLevel = lvl
                }
            }
            if (open == 0) {
                recordConflict(h)
                return false
            }
            metadata[h - baseCount, NativeLearnedMetadata.STAGES] =
                metadata[h - baseCount, NativeLearnedMetadata.STAGES] and 2.inv()
            recheckHead++
            if (open == 1 && !pinUnit(h, unitLit, maxFalseLevel)) return false
        }
        rechecks.clear()
        recheckHead = 0
        return true
    }

    // The first `allFactors` call pins the base units at root; later calls resume from `bcpHead`. Returns the
    // conflicting clause's decision levels, or null at a fixpoint.
    fun propagate(allFactors: Boolean, cancellation: ExecutionControl): IntArray? {
        if (pendingConflict) {
            pendingConflict = false
            return state.conflictLevels
        }
        state.conflictSeedFactors.clear()
        if (!recheck(cancellation)) return if (state.runCancelled) null else state.conflictLevels
        if (pbRows != null && !pbRows!!.checkPending(cancellation)) {
            return if (state.runCancelled) null else state.conflictLevels
        }
        if (unitsPending) {
            unitsPending = false
            var nonRoot = false
            for (i in 0 until learnedUnits.size) {
                val h = learnedUnits[i]
                val unitLit = litOf(h, 0)
                if (litFalse(unitLit)) {
                    unitsPending = true
                    hasNonRootUnits = true
                    recordConflict(h)
                    return state.conflictLevels
                }
                if (!litTrue(unitLit) && !pinUnit(h, unitLit, falseWatchLevel = state.levelToDecisionVar.size)) {
                    unitsPending = true
                    hasNonRootUnits = true
                    return state.conflictLevels
                }
                if (reasons.levelAt(Lit.variable(unitLit)) > 0) nonRoot = true
            }
            hasNonRootUnits = nonRoot
        }
        if (allFactors && !initialized) {
            initialized = true
            state.currentLevel = 0
            for (i in 0 until watchSeed.unitCount) {
                val h = watchSeed.unitAt(i)
                val lit = litOf(h, 0)
                if (litFalse(lit)) {
                    recordConflict(h)
                    return state.conflictLevels
                }
                if (!litTrue(lit)) {
                    state.currentFactor = h
                    if (!state.pinLit(lit, null)) {
                        recordConflict(h)
                        return state.conflictLevels
                    }
                }
            }
            bcpHead = 0
        }
        val pollable = cancellation !== ExecutionControl.Never
        val polling = cancellation.stopPolling
        var fireCount = 0
        watchVisits = 0
        val trail = state.boolPinOrder
        val truthPage = boolTruth.borrowContiguous()
        while (true) {
            while (bcpHead < trail.size) {
                if (pollable) {
                    val due = polling?.due(1) ?: ((fireCount and NATIVE_CANCEL_POLL_MASK) == 0)
                    if (due && cancellation()) {
                        state.runCancelled = true
                        return null
                    }
                    fireCount++
                }
                val v = trail[bcpHead]
                val value = if (truthPage != null) truthPage[v] == 2.toByte() else state.boolValueAt(v)
                val falseLit = Lit.make(v, !value)
                val consistent = propagateFalse(falseLit, truthPage, cancellation, polling)
                if (state.runCancelled) return null
                bcpHead++
                if (!consistent) return state.conflictLevels
                val pbs = pbRows
                if (pbs != null && !pbs.propagateFalse(falseLit, truthPage, cancellation)) {
                    return if (state.runCancelled) null else state.conflictLevels
                }
            }
            // The cutoff checks each clause fixpoint, so its conflicts surface on the level that caused them, and
            // the terms it pins feed BCP again.
            val cutoff = objectiveCutoff ?: return null
            if (!cutoff.propagate(cancellation)) return if (state.runCancelled) null else state.conflictLevels
            if (bcpHead == trail.size) return null
        }
    }

    private fun propagateFalse(
        falseLit: Int,
        truthPage: ByteArray?,
        cancellation: ExecutionControl,
        polling: StopPolling?,
    ): Boolean {
        val pollable = cancellation !== ExecutionControl.Never
        val sourceStart = watches.sourceStart(falseLit)
        val sourceCapacity = watches.sourceCapacity(falseLit, sourceStart)
        val size = watches.sizeForScan(falseLit, sourceCapacity)
        val cleaning = size < 0 || (resume?.cleanupRead ?: -1) >= 0
        val initialSize = if (cleaning) dropRetiredPostings(falseLit, cancellation, polling) else size
        if (initialSize < 0) return false
        val cursor = if (cleaning) null else resume
        val cleaned = cleaning || cursor?.trim == true
        resume = null
        val flat = watches.borrowContiguous(falseLit)
        // Posting and truth reads are charged once per exit instead of one ledger write each.
        var work = 0L
        // A replacement is non-false, so moving a watch can only shrink this literal's list.
        var listSize = initialSize
        var wi = cursor?.index ?: 0
        var pendingScan = cursor?.remaining ?: 0
        val falseLitLevel = reasons.levelAt(Lit.variable(falseLit))
        var pollLeft = NATIVE_WATCH_POLL_STRIDE
        while (wi < listSize) {
            val remainingPostings = listSize - wi
            val chunkStart = if (!pollable || remainingPostings < pollLeft) remainingPostings else pollLeft
            var chunk = chunkStart
            while (chunk > 0) {
                chunk--
                // The posting can become satisfied during a pause, or swap another posting into its slot.
                val remaining = pendingScan
                pendingScan = 0
                val entry = flat?.get(wi) ?: watches.scanSplitPosting(falseLit, wi, sourceStart, sourceCapacity)
                val raw = entry.toInt()
                // A satisfied blocker settles the posting without reading the clause.
                val blocker = (entry ushr 32).toInt()
                work += 2L
                val blockerTruth = watchTruth(blocker, truthPage)
                if (blockerTruth == 2 - (blocker and 1)) {
                    wi++
                    continue
                }
                // Binary-clause inline fast path: the other literal is carried directly in the blocker word.
                if (raw < 0) {
                    val h = raw and Int.MAX_VALUE
                    state.work += work + 1L
                    work = 0L
                    if (blockerTruth == 1 + (blocker and 1)) {
                        if (flat != null && (cleaned || initialSize != listSize)) trimWatchStorage(falseLit)
                        recordConflict(h)
                        return false
                    }
                    if (!pinUnit(h, blocker, falseLitLevel)) {
                        if (flat != null && (cleaned || initialSize != listSize)) trimWatchStorage(falseLit)
                        return false
                    }
                    reasons.recordBinaryAntecedent(Lit.variable(blocker), falseLit)
                    wi++
                    continue
                }
                val h = raw
                val lits: IntArray
                val litStart: Int
                val len: Int
                val learnedRow: IntArray?
                val rowOffset: Int
                val i0: Int
                val i1: Int
                val scanStart: Int
                if (h < baseCount) {
                    lits = baseLitsOf(h)
                    litStart = 0
                    len = lits.size
                    learnedRow = null
                    rowOffset = 0
                    i0 = watchPos[h, 0, len]
                    i1 = watchPos[h, 1, len]
                    scanStart = 0
                } else {
                    val learnedIdx = h - baseCount
                    val page = learnedPayloads.pageFor(learnedIdx)
                    val pSlot = learnedIdx and NativeLearnedPayloads.PAGE_MASK
                    lits = page.slab
                    litStart = page.offsets[pSlot]
                    len = page.lengths[pSlot]
                    learnedRow = metadata.rowValues(learnedIdx)
                    rowOffset = metadata.rowOffset(learnedIdx)
                    i0 = learnedRow[rowOffset + NativeLearnedMetadata.WATCH_FIRST]
                    i1 = learnedRow[rowOffset + NativeLearnedMetadata.WATCH_SECOND]
                    scanStart = learnedRow[rowOffset + NativeLearnedMetadata.SCAN]
                }
                val slot0IsFalse = lits[litStart + i0] == falseLit
                val lIdx = if (slot0IsFalse) i0 else i1
                val otherIdx = if (slot0IsFalse) i1 else i0
                val otherLit = lits[litStart + otherIdx]
                val otherTruth = watchTruth(otherLit, truthPage)
                work++
                if (otherTruth == 2 - (otherLit and 1)) {
                    if (flat != null || watches.prefixWriteScratchBytes(falseLit, wi) == 0L) {
                        work += watches.refreshBlocker(falseLit, wi, packNativeWatch(h, otherLit))
                    }
                    wi++
                    continue
                }
                val workBeforeScan = if (len > 3 && pollable) state.work else 0L
                val replacement = findNonFalse(
                    lits, litStart, len, lIdx, otherIdx, scanStart, truthPage, cancellation, polling, remaining,
                )
                if (replacement < -1) {
                    state.work += work
                    return pauseWatch(
                        WatchResume(wi, cleaned || initialSize != listSize, remaining = replacement.inv()),
                    )
                }
                if (len > 3 && pollable) {
                    val scanned = (state.work - workBeforeScan).toInt()
                    val unpolled = if (scanned <= NATIVE_WATCH_POLL_STRIDE) scanned
                    else scanned and (NATIVE_WATCH_POLL_STRIDE - 1)
                    pollLeft -= unpolled
                }
                if (replacement >= 0) {
                    val slot = if (slot0IsFalse) 0 else 1
                    if (learnedRow == null) {
                        work += watchPos.move(h, slot, len, replacement)
                    } else {
                        learnedRow[rowOffset + NativeLearnedMetadata.SCAN] =
                            if (replacement + 1 == len) 0 else replacement + 1
                        learnedRow[rowOffset + NativeLearnedMetadata.WATCH_FIRST + slot] = replacement
                    }
                    val newLit = lits[litStart + replacement]
                    // Swap-pop; the moved posting is processed at the same index. Only a list under the cleanup
                    // cursor has scan state to keep.
                    if (falseLit == watchCleanupLiteral) {
                        state.work += watchRemovalWork(falseLit, wi)
                        removeWatchAt(falseLit, wi)
                    } else {
                        work += watches.removalWork(falseLit) + 4L + watches.prefixWriteWork(falseLit, wi)
                        val last = listSize - 1
                        val tail = flat?.get(last)
                            ?: watches.scanSplitPosting(falseLit, last, sourceStart, sourceCapacity)
                        watches[falseLit, wi] = tail
                        watches.removeLast(falseLit)
                    }
                    listSize--
                    addWatch(newLit, h, otherLit, pendingWork = work)
                    if (pollable && pollLeft <= chunkStart - chunk) break
                    continue
                }
                state.work += work + 1L
                work = 0L
                if (otherTruth == 1 + (otherLit and 1)) {
                    if (flat != null && (cleaned || initialSize != listSize)) trimWatchStorage(falseLit)
                    recordConflict(h)
                    return false
                }
                if (!pinUnit(h, otherLit, falseLitLevel)) {
                    if (flat != null && (cleaned || initialSize != listSize)) trimWatchStorage(falseLit)
                    return false
                }
                wi++
                if (pollable && pollLeft <= chunkStart - chunk) break
            }
            if (pollable && wi < listSize) {
                pollLeft -= chunkStart - chunk
                if (pollLeft <= 0) {
                    val spent = NATIVE_WATCH_POLL_STRIDE - pollLeft
                    pollLeft = NATIVE_WATCH_POLL_STRIDE
                    if (watchPollDue(polling, spent)) {
                        state.work += work
                        work = 0L
                        if (cancellation()) return pauseWatch(WatchResume(wi, cleaned || initialSize != listSize))
                    }
                }
            }
        }
        state.work += work
        if (flat != null && (cleaned || initialSize != listSize)) trimWatchStorage(falseLit)
        return true
    }

    private fun trimWatchStorage(lit: Int) {
        val grant = availableWatchWork()
        if (grant > 0L) state.work += watches.trimAfterFalseSweep(lit, grant)
    }

    private fun watchTruth(lit: Int, truthPage: ByteArray?): Int {
        val variable = Lit.variable(lit)
        return (if (truthPage == null) boolTruth[variable] else truthPage[variable]).toInt()
    }

    // A nonnegative result is a replacement, -1 exhausts the clause, and a complemented positive count
    // preserves the unexamined suffix of a circular scan across a cooperative pause.
    private fun findNonFalse(
        lits: IntArray,
        litStart: Int,
        len: Int,
        lIdx: Int,
        otherIdx: Int,
        scanStart: Int,
        truthPage: ByteArray?,
        cancellation: ExecutionControl,
        polling: StopPolling?,
        pending: Int,
    ): Int {
        if (len == 3) {
            val remaining = 3 - lIdx - otherIdx
            val lit = lits[litStart + remaining]
            state.work++
            return if (watchTruth(lit, truthPage) != 1 + (lit and 1)) remaining else -1
        }
        var inspected = 0L
        val pollable = cancellation !== ExecutionControl.Never
        // Backtracking can reopen a prefix that an earlier scan passed while every literal was false.
        var remaining = if (pending == 0) len else pending
        var k = if (pending == 0) {
            scanStart
        } else if (scanStart >= remaining) {
            scanStart - remaining
        } else {
            len - remaining + scanStart
        }
        while (remaining > 0) {
            var chunk = if (!pollable || remaining <= NATIVE_WATCH_POLL_STRIDE) remaining else NATIVE_WATCH_POLL_STRIDE
            remaining -= chunk
            while (chunk-- > 0) {
                if (k != lIdx && k != otherIdx) {
                    val lit = lits[litStart + k]
                    inspected++
                    if (watchTruth(lit, truthPage) != 1 + (lit and 1)) {
                        state.work += inspected
                        return k
                    }
                }
                if (++k == len) k = 0
            }
            if (remaining > 0 && watchPollDue(polling, NATIVE_WATCH_POLL_STRIDE)) {
                state.work += inspected
                inspected = 0L
                if (cancellation()) return remaining.inv()
            }
        }
        state.work += inspected
        return -1
    }

    private companion object {
        const val RETIRED = 4
        const val RECENT_USED = 8
        const val MISMATCHED_LEVEL_PIN = 64
    }
}
