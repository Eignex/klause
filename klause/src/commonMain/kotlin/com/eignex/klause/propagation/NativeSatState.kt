package com.eignex.klause.propagation

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Lit
import com.eignex.klause.solver.search.ClausePages
import com.eignex.klause.solver.search.LearnedKind
import com.eignex.klause.solver.search.LearnedRowStage
import com.eignex.klause.solver.search.LearnedStage
import com.eignex.klause.solver.search.OWN_ORIGIN
import com.eignex.klause.solver.search.ReclamationPreparation
import com.eignex.klause.util.COLUMN_PROMOTION_MAX_BYTES
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.StopPolling
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet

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
    private val learnedPayloads = ClausePages()
    private var incrementalClauseCount = 0
    private var capPendingReplayCalls = 0L

    // Rows carry their watch positions beside the policy columns, so a visit reads one page.
    private val metadata = NativeLearnedMetadata()
    internal val policy = LearnedRowPolicy(metadata, state.learned.lifecycle)
    private val learnedCount: Int get() = metadata.size
    private val retiredCount: Int get() = policy.retiredCount
    private val learnedUnits = IntArrayList()
    private var unitsPending = false
    private var hasNonRootUnits = false
    internal val hasPendingUnits: Boolean get() = unitsPending
    private val rechecks = IntArrayList()
    private var recheckHead = 0
    private var mismatchedLevelLearnedPins = 0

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
    private var scanPollLeft = 0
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
        val slot = index and ClausePages.PAGE_MASK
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

    internal fun sweepRetiredMetadata(budget: ReclamationPreparation) {
        policy.sweepRetiredRows(budget, rowWork = 20L)
        if (retiredCount > 0) trimLearnedCandidates(policy.capCandidates, budget)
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
        val slot = index and ClausePages.PAGE_MASK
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
        if (h >= baseCount && policy.originOf(h - baseCount) == RETAINED_QUERY_ORIGIN) markUsed(h)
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
        policy.addStage(h - baseCount, LearnedRowStage.CONSUMED)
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
            policy.permanentClauseCount++
        } else {
            state.work += policy.addCapCandidate(i)
        }
        state.work += 2L
        return baseCount + i
    }

    internal val incrementalCount: Int get() = incrementalClauseCount
    internal val isQuiescentAtRoot: Boolean
        get() = !pendingConflict && bcpHead == state.boolPinOrder.size && !state.runCancelled
    fun pbOverCap(cap: Int): Boolean = pbRows?.overCap(cap) == true
    fun reducePb(cap: Int, tiered: Boolean, glue: Int, mid: Int, retiredPerMille: Int = 0): Int =
        pbRows?.reduce(cap, tiered, glue, mid, retiredPerMille) ?: 0

    private fun retiredOf(i: Int): Boolean = policy.retiredOf(i)

    internal fun maintainCapWindow(
        cap: Int,
        maxWork: Long,
        maxScratchBytes: Long,
        cancelled: () -> Boolean,
        canDrop: (Int) -> Boolean,
        keep: (Int) -> Boolean,
        retiredPerMille: Int = 0,
    ): Int {
        policy.capCalls++
        if (unitsPending || recheckHead < rechecks.size) capPendingReplayCalls++
        if (maxScratchBytes < 64L || !initialized || pendingConflict ||
            bcpHead != state.boolPinOrder.size || state.runCancelled
        ) {
            policy.capBoundaryDefers++
            return 0
        }
        return state.runCapWindow(policy, maxWork, maxScratchBytes, cancelled) { budget ->
            policy.capRanking.advance(
                cap,
                policy.permanentClauseCount - incrementalClauseCount,
                budget,
                capPolicy(budget, canDrop, keep),
                retiredPerMille,
            )
        }
    }

    private fun capPolicy(
        budget: ReclamationPreparation,
        mayDrop: (Int) -> Boolean,
        retain: (Int) -> Boolean,
    ): LearnedCapPolicy = object : LearnedRowCapPolicy(policy) {
        private var prepared = -1
        private var protected = false
        override fun keep(index: Int): Boolean {
            val retained = retain(index)
            return retained || protected
        }
        override fun prepare(index: Int): Boolean {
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
        length <= 1 || policy.hasStage(index, LearnedRowStage.RECHECK_QUEUED) || policy.boolReasonsOf(index) > 0

    internal fun noteBoolReason(factor: Int, delta: Int) {
        if (NativePbRows.isNativePbFactor(factor)) {
            pbRows?.noteBoolReason(NativePbRows.rowIdOfFactor(factor), delta)
            return
        }
        val index = factor - baseCount
        if (index !in 0 until learnedCount) return
        state.work += 2L
        policy.addBoolReasons(index, delta)
    }

    internal fun retireSelectedLearnedClause(index: Int, budget: ReclamationPreparation): LearnedRetirementResult {
        if (!initialized || pendingConflict || bcpHead != state.boolPinOrder.size || state.runCancelled) {
            return LearnedRetirementResult(LearnedRetirementStatus.Deferred)
        }
        if (index !in 0 until learnedCount) return LearnedRetirementResult(LearnedRetirementStatus.AlreadyGone,
            payloadReleased = true, physicalReleased = true)
        if (retiredOf(index)) return LearnedRetirementResult(LearnedRetirementStatus.AlreadyGone,
            payloadReleased = true)
        budget.visit(16L)
        if (policy.permanentOf(index) || capProtected(index, literalCountOf(index))) {
            return LearnedRetirementResult(LearnedRetirementStatus.ProtectedFloor)
        }
        retireRow(index, budget)
        return LearnedRetirementResult(LearnedRetirementStatus.Retired, payloadReleased = true)
    }

    private fun retireStoredRow(index: Int) {
        flagRetiredPostings(index)
        learnedPayloads.release(index)
        if (policy.hasStage(index, LearnedRowStage.MISMATCHED_LEVEL_PIN)) mismatchedLevelLearnedPins--
        policy.clearStage(index, LearnedRowStage.MISMATCHED_LEVEL_PIN)
        policy.retire(index, LearnedKind.Clause)
    }

    private fun retireRow(index: Int, budget: ReclamationPreparation) {
        budget.fund(40L)
        retireStoredRow(index)
        policy.capRanking.invalidateRetiredHandles()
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
        for (index in learnedCount - 1 downTo floor) {
            state.work++
            if (!retiredOf(index) && !policy.permanentOf(index) && policy.originOf(index) == OWN_ORIGIN) {
                check(policy.boolReasonsOf(index) == 0)
                if (literalCountOf(index) == 1) units = true
                retireRow(index, budget)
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
        if (policy.capCalls != 0L) {
            putAll(policy.capWindowStatistics())
            put("learnedCapNativeBackend", 1L)
            put("learnedMetadataPendingRows", policy.pendingReleases.toLong())
            put("learnedCapPendingReplayCalls", capPendingReplayCalls)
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
        if (policy.noteUse(i, LearnedKind.Clause)) state.work += 3L
    }

    internal fun prepareReclamationStorage(budget: ReclamationPreparation) {
        learnedPayloads.prepareRemap(budget)
        metadata.prepareRemap(budget)
        budget.atomic(1L)
        for (column in listOf(learnedUnits, rechecks, policy.capCandidates)) budget.atomicCopy(column)
        watches.prepareReclamationStorage(budget)
    }

    internal fun prepareReclamation(
        budget: ReclamationPreparation,
        retained: BooleanArray,
        keep: (Int, Int) -> Boolean,
    ) {
        for (i in 0 until learnedCount) {
            budget.visit()
            retained[i] = retained[i] || (!retiredOf(i) &&
                (policy.permanentOf(i) || keep(i, policy.lbdOf(i))))
        }
        for (i in recheckHead until rechecks.size) {
            budget.visit()
            val index = rechecks[i] - baseCount
            if (!retiredOf(index) && !policy.hasStage(index, LearnedRowStage.CONSUMED)) retained[index] = true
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
        incrementalClauseCount = 0
        mismatchedLevelLearnedPins = 0
        state.work += policy.resetCapIndex()
        for (i in 0 until learnedCount) {
            state.work++
            val target = remap[i]
            if (target < 0) continue
            state.work += learnedPayloads.move(i, target)
            state.work += metadata.move(i, target)
            if (policy.hasStage(target, LearnedRowStage.MISMATCHED_LEVEL_PIN)) {
                mismatchedLevelLearnedPins++
            }
            if (policy.permanentOf(target)) {
                policy.permanentClauseCount++
                if (policy.originOf(target) == INCREMENTAL_MODEL_ORIGIN) {
                    incrementalClauseCount++
                }
            }
            if (retiredOf(target)) {
                state.work += 8L
                policy.restoreRetired(target)
            } else if (!policy.permanentOf(target)) {
                state.work++
                policy.addCapCandidate(target)
            }
        }
        state.work += metadata.truncateTo(survivors)
        state.work += learnedPayloads.trimTo(survivors)
        learnedUnits.clear()
        for (i in 0 until learnedCount) {
            state.work++
            if (!retiredOf(i) && clauseLen(baseCount + i) == 1) learnedUnits.add(baseCount + i)
        }
        hasNonRootUnits = learnedUnits.size > 0
        for (column in listOf(learnedUnits, rechecks, policy.capCandidates)) {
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
        noteUnitLevel(h, falseWatchLevel, curLevel)
        return true
    }

    // Both watches have been evaluated and the replacement scan cannot assign a literal.
    private fun pinWatchUnit(h: Int, unitLit: Int, falseWatchLevel: Int) {
        state.currentFactor = h
        val curLevel = state.levelToDecisionVar.size
        state.currentLevel = curLevel
        state.pinFreshBool(Lit.variable(unitLit), Lit.isPositive(unitLit), null)
        noteUnitLevel(h, falseWatchLevel, curLevel)
    }

    private fun noteUnitLevel(h: Int, falseWatchLevel: Int, curLevel: Int) {
        if (h >= baseCount && falseWatchLevel < curLevel) {
            val index = h - baseCount
            if (!policy.hasStage(index, LearnedRowStage.MISMATCHED_LEVEL_PIN)) {
                policy.addStage(index, LearnedRowStage.MISMATCHED_LEVEL_PIN)
                mismatchedLevelLearnedPins++
            }
        }
    }

    internal fun onRootPinRetracted(fid: Int) {
        if (learnedUnits.size > 0) hasNonRootUnits = true
        val index = fid - baseCount
        if (index !in 0 until learnedCount || retiredOf(index)) return
        if (policy.hasStage(index, LearnedRowStage.RECHECK_QUEUED)) return
        policy.addStage(index, LearnedRowStage.RECHECK_QUEUED)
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
        if (!policy.hasStage(index, LearnedRowStage.MISMATCHED_LEVEL_PIN)) return
        mismatchedLevelLearnedPins--
        policy.clearStage(index, LearnedRowStage.MISMATCHED_LEVEL_PIN)
        if (policy.hasStage(index, LearnedRowStage.RECHECK_QUEUED)) return
        policy.addStage(index, LearnedRowStage.RECHECK_QUEUED)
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
            policy.clearStage(h - baseCount, LearnedRowStage.RECHECK_QUEUED)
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

    private fun fillReplacementPosting(lit: Int, offset: Int, repPage: LongArray, slot: Int): Long {
        val handle = watchSeed.handleAt(offset)
        val row = baseLitsOf(handle)
        val first = row[0]
        val entry = packNativeWatch(handle, if (first == lit) row[1] else first, binary = row.size == 2)
        repPage[slot] = entry or Long.MIN_VALUE
        return entry
    }

    private fun settleNonBinaryWatch(
        falseLit: Int,
        h: Int,
        baseRow: IntArray?,
        wi: Int,
        listSize: Int,
        sourceCapacity: Int,
        flat: LongArray?,
        refreshEntries: LongArray?,
        refreshIndex: Int,
        refreshTag: Long,
        truthPage: ByteArray?,
        falseLitLevel: Int,
        cancellation: ExecutionControl,
        polling: StopPolling?,
        remaining: Int,
        shouldTrim: Boolean,
    ): Int {
        val pollable = cancellation !== ExecutionControl.Never
        val lits: IntArray
        val litStart: Int
        val len: Int
        val learnedRow: IntArray?
        val rowOffset: Int
        val i0: Int
        val i1: Int
        if (h < baseCount) {
            lits = baseRow ?: baseLitsOf(h)
            litStart = 0
            len = lits.size
            learnedRow = null
            rowOffset = 0
            i0 = watchPos[h, 0, len]
            i1 = watchPos[h, 1, len]
        } else {
            val learnedIdx = h - baseCount
            val page = learnedPayloads.pageFor(learnedIdx)
            val pSlot = learnedIdx and ClausePages.PAGE_MASK
            lits = page.slab
            litStart = page.offsets[pSlot]
            len = page.lengths[pSlot]
            learnedRow = metadata.rowValues(learnedIdx)
            rowOffset = metadata.rowOffset(learnedIdx)
            i0 = learnedRow[rowOffset + NativeLearnedMetadata.WATCH_FIRST]
            i1 = learnedRow[rowOffset + NativeLearnedMetadata.WATCH_SECOND]
        }
        val slot0IsFalse = lits[litStart + i0] == falseLit
        val lIdx = if (slot0IsFalse) i0 else i1
        val otherIdx = if (slot0IsFalse) i1 else i0
        val otherLit = lits[litStart + otherIdx]
        val otherTruth = watchTruth(otherLit, truthPage)
        state.work++
        if (otherTruth == 2 - (otherLit and 1)) {
            if (refreshEntries != null) {
                refreshEntries[refreshIndex] = packNativeWatch(h, otherLit) or refreshTag
            }
            return SETTLE_KEEP
        }
        val replacement: Int
        if (len == 3) {
            val rep = 3 - lIdx - otherIdx
            val lit = lits[litStart + rep]
            state.work++
            replacement = if (watchTruth(lit, truthPage) != 1 + (lit and 1)) rep else -1
        } else {
            val scanStart = if (learnedRow == null) 0 else learnedRow[rowOffset + NativeLearnedMetadata.SCAN]
            val workBeforeScan = if (pollable) state.work else 0L
            replacement = findNonFalse(
                lits, litStart, len, lIdx, otherIdx, scanStart, truthPage, cancellation, polling, remaining,
            )
            if (replacement < -1) {
                pauseWatch(WatchResume(wi, shouldTrim, remaining = replacement.inv()))
                return SETTLE_PAUSED
            }
            if (pollable) {
                val scanned = (state.work - workBeforeScan).toInt()
                val unpolled = if (scanned <= NATIVE_WATCH_POLL_STRIDE) scanned
                else scanned and (NATIVE_WATCH_POLL_STRIDE - 1)
                scanPollLeft -= unpolled
            }
        }
        if (replacement >= 0) {
            val slot = if (slot0IsFalse) 0 else 1
            if (learnedRow == null) {
                state.work += watchPos.move(h, slot, len, replacement)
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
                state.work += watches.swapRemoveScanned(falseLit, wi, listSize, sourceCapacity, flat)
            }
            addWatch(newLit, h, otherLit, pendingWork = 0L)
            return SETTLE_MOVED
        }
        state.work++
        if (otherTruth != 0) {
            if (flat != null && shouldTrim) trimWatchStorage(falseLit)
            recordConflict(h)
            return SETTLE_CONFLICT
        }
        pinWatchUnit(h, otherLit, falseLitLevel)
        return SETTLE_UNIT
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
        if (initialSize == 0) return true
        val flat = watches.borrowContiguous(falseLit)
        val overflowEntries = if (flat == null && initialSize > sourceCapacity) {
            watches.borrowOverflow(falseLit)
        } else null
        val compactSeed = watchSeed.isCompact
        val baseLits = baseClauseLits
        // Posting and truth reads are charged once per exit instead of one ledger write each.
        var work = 0L
        // A replacement is non-false, so moving a watch can only shrink this literal's list.
        var listSize = initialSize
        var wi = cursor?.index ?: 0
        var pendingScan = cursor?.remaining ?: 0
        val falseLitLevel = reasons.levelAt(Lit.variable(falseLit))
        scanPollLeft = NATIVE_WATCH_POLL_STRIDE
        while (wi < listSize) {
            val remainingPostings = listSize - wi
            val limit = if (!pollable || remainingPostings < scanPollLeft) remainingPostings else scanPollLeft
            val chunkStart: Int
            var chunk: Int
            if (flat != null || wi >= sourceCapacity) {
                val entries = flat ?: checkNotNull(overflowEntries)
                val spanBias = if (flat != null) 0 else -sourceCapacity
                chunkStart = limit
                chunk = chunkStart
                while (chunk > 0) {
                    chunk--
                    val remaining = pendingScan
                    pendingScan = 0
                    val slot = wi + spanBias
                    val entry = entries[slot]
                    val raw = entry.toInt()
                    val blocker = (entry ushr 32).toInt()
                    work += 2L
                    val blockerTruth = watchTruth(blocker, truthPage)
                    if (blockerTruth == 2 - (blocker and 1)) {
                        wi++
                        continue
                    }
                    if (raw < 0) {
                        val h = raw and Int.MAX_VALUE
                        state.work += work + 1L
                        work = 0L
                        if (blockerTruth != 0) {
                            if (flat != null && (cleaned || initialSize != listSize)) trimWatchStorage(falseLit)
                            recordConflict(h)
                            return false
                        }
                        pinWatchUnit(h, blocker, falseLitLevel)
                        reasons.recordBinaryAntecedent(Lit.variable(blocker), falseLit)
                        wi++
                        continue
                    }
                    state.work += work
                    work = 0L
                    val outcome = settleNonBinaryWatch(
                        falseLit, raw, null, wi, listSize, sourceCapacity, flat, entries, slot, 0L,
                        truthPage, falseLitLevel, cancellation, polling, remaining, cleaned || initialSize != listSize,
                    )
                    if (outcome < 0) return false
                    if (outcome == SETTLE_MOVED) listSize-- else wi++
                    if (outcome != SETTLE_KEEP && pollable && scanPollLeft <= chunkStart - chunk) break
                }
            } else {
                val offset = sourceStart + wi
                val repSlot = offset and NATIVE_REPLACEMENT_MASK
                val pageRemaining = minOf(sourceCapacity - wi, NATIVE_REPLACEMENT_SIZE - repSlot)
                chunkStart = if (limit < pageRemaining) limit else pageRemaining
                chunk = chunkStart
                val repPage = watches.replacementPage(offset)
                if (repPage != null) {
                    val spanBias = repSlot - wi
                    while (chunk > 0) {
                        chunk--
                        val remaining = pendingScan
                        pendingScan = 0
                        val slot = wi + spanBias
                        val cached = repPage[slot]
                        val entry = if (cached != 0L) cached and Long.MAX_VALUE
                        else fillReplacementPosting(falseLit, sourceStart + wi, repPage, slot)
                        val raw = entry.toInt()
                        val blocker = (entry ushr 32).toInt()
                        work += 2L
                        val blockerTruth = watchTruth(blocker, truthPage)
                        if (blockerTruth == 2 - (blocker and 1)) {
                            wi++
                            continue
                        }
                        if (raw < 0) {
                            val h = raw and Int.MAX_VALUE
                            state.work += work + 1L
                            work = 0L
                            if (blockerTruth != 0) {
                                recordConflict(h)
                                return false
                            }
                            pinWatchUnit(h, blocker, falseLitLevel)
                            reasons.recordBinaryAntecedent(Lit.variable(blocker), falseLit)
                            wi++
                            continue
                        }
                        state.work += work
                        work = 0L
                        val outcome = settleNonBinaryWatch(
                            falseLit, raw, null, wi, listSize, sourceCapacity, null, repPage, slot, Long.MIN_VALUE,
                            truthPage, falseLitLevel, cancellation, polling, remaining,
                            cleaned || initialSize != listSize,
                        )
                        if (outcome < 0) return false
                        if (outcome == SETTLE_MOVED) listSize-- else wi++
                        if (outcome != SETTLE_KEEP && pollable && scanPollLeft <= chunkStart - chunk) break
                    }
                } else {
                    val handles = watchSeed.handlePage(offset)
                    val spanBias = (offset and NATIVE_POSTING_MASK) - wi
                    while (chunk > 0) {
                        chunk--
                        val remaining = pendingScan
                        pendingScan = 0
                        val slot = wi + spanBias
                        val h = if (compactSeed) readCompactPostingHandle(handles, slot) else handles[slot]
                        val row = if (baseLits != null) baseLits[h] else (baseFactors[h] as Clause).literals
                        val first = row[0]
                        val blocker = if (first == falseLit) row[1] else first
                        work += 2L
                        val blockerTruth = watchTruth(blocker, truthPage)
                        if (blockerTruth == 2 - (blocker and 1)) {
                            wi++
                            continue
                        }
                        if (row.size == 2) {
                            state.work += work + 1L
                            work = 0L
                            if (blockerTruth != 0) {
                                recordConflict(h)
                                return false
                            }
                            pinWatchUnit(h, blocker, falseLitLevel)
                            reasons.recordBinaryAntecedent(Lit.variable(blocker), falseLit)
                            wi++
                            continue
                        }
                        state.work += work
                        work = 0L
                        val outcome = settleNonBinaryWatch(
                            falseLit, h, row, wi, listSize, sourceCapacity, null, null, 0, 0L,
                            truthPage, falseLitLevel, cancellation, polling, remaining,
                            cleaned || initialSize != listSize,
                        )
                        if (outcome < 0) return false
                        if (outcome == SETTLE_MOVED) {
                            listSize--
                            break
                        }
                        wi++
                        if (outcome == SETTLE_UNIT && pollable && scanPollLeft <= chunkStart - chunk) break
                    }
                }
            }
            if (pollable && wi < listSize) {
                scanPollLeft -= chunkStart - chunk
                if (scanPollLeft <= 0) {
                    val spent = NATIVE_WATCH_POLL_STRIDE - scanPollLeft
                    scanPollLeft = NATIVE_WATCH_POLL_STRIDE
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
    // preserves the unexamined suffix of a circular scan across a cooperative pause. Unpolled dense scans
    // walk two flat spans [scanStart, len) and [0, scanStart) without wrap or chunk bookkeeping.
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
    ): Int = if (
        pending == 0 && truthPage != null &&
        (cancellation === ExecutionControl.Never || len <= NATIVE_WATCH_POLL_STRIDE)
    ) {
        findNonFalseDense(lits, litStart, len, lIdx, otherIdx, scanStart, truthPage)
    } else {
        findNonFalsePolled(lits, litStart, len, lIdx, otherIdx, scanStart, truthPage, cancellation, polling, pending)
    }

    private fun findNonFalseDense(
        lits: IntArray,
        litStart: Int,
        len: Int,
        lIdx: Int,
        otherIdx: Int,
        scanStart: Int,
        truth: ByteArray,
    ): Int {
        val end = litStart + len
        val mid = litStart + scanStart
        val lPos = litStart + lIdx
        val otherPos = litStart + otherIdx
        var inspected = 0
        var p = mid
        while (p < end) {
            if (p != lPos && p != otherPos) {
                val lit = lits[p]
                inspected++
                if (truth[lit ushr 1].toInt() != 1 + (lit and 1)) {
                    state.work += inspected
                    return p - litStart
                }
            }
            p++
        }
        p = litStart
        while (p < mid) {
            if (p != lPos && p != otherPos) {
                val lit = lits[p]
                inspected++
                if (truth[lit ushr 1].toInt() != 1 + (lit and 1)) {
                    state.work += inspected
                    return p - litStart
                }
            }
            p++
        }
        state.work += inspected
        return -1
    }

    private fun findNonFalsePolled(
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
            do {
                val span = minOf(chunk, len - k)
                chunk -= span
                val end = k + span
                while (k < end) {
                    if (k == lIdx || k == otherIdx) {
                        k++
                        continue
                    }
                    val lit = lits[litStart + k]
                    inspected++
                    if (watchTruth(lit, truthPage) != 1 + (lit and 1)) {
                        state.work += inspected
                        return k
                    }
                    k++
                }
                if (k == len) k = 0
            } while (chunk > 0)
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
        const val SETTLE_KEEP = 0
        const val SETTLE_MOVED = 1
        const val SETTLE_UNIT = 2
        const val SETTLE_CONFLICT = -1
        const val SETTLE_PAUSED = -2
    }
}
