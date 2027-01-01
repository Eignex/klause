package com.eignex.klause.propagation

import com.eignex.klause.ir.Lit
import com.eignex.klause.solver.search.ClausePages
import com.eignex.klause.solver.search.FlatWatchTable
import com.eignex.klause.solver.search.LEARNED_POLICY_INITIAL_ROWS
import com.eignex.klause.solver.search.LearnedClauseQueue
import com.eignex.klause.solver.search.LearnedKind
import com.eignex.klause.solver.search.LearnedRecheckQueue
import com.eignex.klause.solver.search.LearnedRowStage
import com.eignex.klause.solver.search.LearnedStage
import com.eignex.klause.solver.search.ReclamationPreparation
import com.eignex.klause.solver.search.compactRetiredIds
import com.eignex.klause.solver.search.evaluateClauseSlice
import com.eignex.klause.solver.search.findCircularWatchReplacement
import com.eignex.klause.solver.search.packWatchPosting
import com.eignex.klause.solver.search.selectTwoWatches
import com.eignex.klause.solver.search.watchPostingBlocker
import com.eignex.klause.solver.search.watchPostingClause
import com.eignex.klause.solver.search.watchPostingIsBinary
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.StopPolling
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntConsumer

// Stateless marker occupying `learned.store[index]` for a flat learned clause managed by `GeneralLearnedClauses`.
// Keeps policy columns, cap ranking, retirement and export aligned with non-clause learned rows at zero per-clause
// object cost.
internal object FlatLearnedClausePropagator : LearnedPropagator {
    override val boolVars: IntArray get() = emptyIntArray()
    override val intVars: IntArray get() = emptyIntArray()
    override fun propagate(state: PropagationState, factorId: Int): Boolean = true
    override fun conflictReason(state: PropagationState, factorId: Int): IntArray? =
        state.generalLearnedClauses?.literalsCopy(factorId - state.baseFactorCount)
}

// Flat two-watched-literal BCP engine for general-lane learned clauses over both Boolean literals and lazy integer
// bound/equality atoms. Literals live in immutable paged slabs (`ClausePages`), watched positions live in
// parallel `watch0`/`watch1` arrays, and postings pack `(blocker, binaryFlag, learnedIndex)` into a single `Long` per
// watch without hash maps, per-clause propagator objects, or factor-queue dispatch.
internal class GeneralLearnedClauses(private val state: PropagationState) {

    private val payloads = ClausePages(trackScan = true)
    private var watch0: IntArray = emptyIntArray()
    private var watch1: IntArray = emptyIntArray()

    // Flat watch lists indexed directly by unified literal id (`0 until 2 * numBoolVars` for Booleans,
    // `>= 2 * numBoolVars` for integer atoms). Grown on demand as atoms materialize.
    private val watches = FlatWatchTable(
        initialDirectoryCapacity = FLAT_WATCH_DIRECTORY_INITIAL_CAPACITY,
        initialListCapacity = FLAT_WATCH_INITIAL_CAPACITY,
        trimDivisor = FLAT_WATCH_TRIM_DIVISOR,
    )

    // Deferred attachments (imported/unfired len >= 2 clauses waiting for the next fixpoint to evaluate them).
    private val pendingAttach = LearnedClauseQueue()

    // Clauses queued for evaluation in the current fixpoint (freshly added, activated imports, or retracted pins).
    private val rechecks = LearnedRecheckQueue()

    // Unit clauses (len == 1) re-evaluated on retraction whenever any unit sits above root.
    private val learnedUnits = IntArrayList()
    private var unitsPending = false
    private var unitsActive = false
    private var hasNonRootUnits = false
    private var unitCursor = 0

    // Trail of active integer-atom pins made by flat clauses: `atomReasonPinPos[k]` packs
    // `(pinPos shl 2) | (rootBit shl 1) | lazyBit` and `atomReasonIndex[k]` holds `learnedIndex`. Keeps
    // `LearnedRowColumn.BOOL_REASONS` exact for both Boolean and atom reasons so cap-window retirement stays O(1).
    private val atomReasonPinPos = IntArrayList()
    private val atomReasonIndex = IntArrayList()
    private var liveLazyAtomReasons = 0

    // Trail cursor over `state.boolPinOrder` (which records both Boolean pins and atom establishments).
    var bcpHead: Int = state.boolPinOrder.size
    private var resumeLit: Int = Lit.NONE
    private var resumeIndex: Int = 0
    private var watchVisits: Int = 0
    private var pollFloor: Int = PROPAGATION_CANCEL_FLOOR
    private var paused: Boolean = false
    private var cancelIsPauseMode: Boolean = false
    private var stepBudget: Int = Int.MAX_VALUE

    private var retiredCount = 0

    private val reasonSlice = ReasonSlice()

    val pendingAttachmentCount: Int
        get() = pendingAttach.pendingCount

    val hasPendingUnits: Boolean
        get() = unitsPending || unitsActive

    val referenceScanWork: Long
        get() = atomReasonIndex.size.toLong() + pendingAttachmentCount + rechecks.pendingCount

    val hasRootFixpointWork: Boolean
        get() = unitsActive ||
            rechecks.isNotEmpty ||
            resumeLit != Lit.NONE ||
            bcpHead < state.boolPinOrder.size

    val hasPending: Boolean
        get() = pendingAttach.isNotEmpty ||
            rechecks.isNotEmpty ||
            unitsPending ||
            unitsActive ||
            resumeLit != Lit.NONE

    val hasWork: Boolean
        get() = hasPending || bcpHead < state.boolPinOrder.size

    private fun watchPollDue(polling: StopPolling?): Boolean {
        val visits = watchVisits++
        if (visits < pollFloor) return false
        return polling?.due(1) ?: ((visits and NATIVE_CANCEL_POLL_MASK) == 0)
    }

    private fun ensureWatchSlots(learnedIndex: Int) {
        if (learnedIndex < watch0.size) return
        val oldCap = watch0.size
        var newCap = if (oldCap == 0) LEARNED_POLICY_INITIAL_ROWS else oldCap
        while (newCap <= learnedIndex) newCap = if (newCap > Int.MAX_VALUE / 2) learnedIndex + 1 else newCap * 2
        state.work += newCap * 2L
        watch0 = watch0.copyOf(newCap)
        watch1 = watch1.copyOf(newCap)
    }

    private fun addWatch(lit: Int, learnedIndex: Int, blocker: Int, binary: Boolean) {
        watches.add(lit, learnedIndex, blocker, binary) { state.work += it }
    }

    fun isFlatClause(learnedIndex: Int): Boolean =
        learnedIndex in 0 until state.learned.size &&
            !state.learned.retiredOf(learnedIndex) &&
            state.learned.store[learnedIndex] === FlatLearnedClausePropagator

    fun literalCountOf(learnedIndex: Int): Int =
        if (learnedIndex in 0 until payloads.size) payloads.length(learnedIndex) else 0

    fun literalOf(learnedIndex: Int, k: Int): Int = payloads.literalAt(learnedIndex, k)

    fun literalsCopy(learnedIndex: Int): IntArray = payloads[learnedIndex]

    fun fillClauseSlice(learnedIndex: Int, out: ReasonSlice): Boolean = payloads.fillSlice(learnedIndex, out)

    fun hasClauseAntecedent(fid: Int): Boolean {
        val index = fid - state.baseFactorCount
        return index in 0 until payloads.size && payloads.length(index) > 1
    }

    fun fillAntecedentSlice(fid: Int, out: ReasonSlice): Boolean {
        val index = fid - state.baseFactorCount
        return fillClauseSlice(index, out) && out.end - out.start > 1
    }

    fun antecedentsForVar(fid: Int, variable: Int): IntArray? {
        val index = fid - state.baseFactorCount
        if (!fillClauseSlice(index, reasonSlice)) return null
        return antecedentsExceptVar(reasonSlice.data, reasonSlice.start, reasonSlice.end - reasonSlice.start, variable)
    }

    fun explainAtomPin(learnedIndex: Int, forcedVar: Int): IntArray? {
        if (!fillClauseSlice(learnedIndex, reasonSlice)) return null
        return antecedentsExceptVar(reasonSlice.data, reasonSlice.start, reasonSlice.end - reasonSlice.start, forcedVar)
    }

    fun forEachBinaryPartner(lit: Int, action: IntConsumer) {
        val learned = state.learned
        watches.forEachBinaryPartner(
            lit = lit,
            onVisit = {
                state.work++
                state.finiteWork.check()
            },
            isRetired = { learned.retiredBit(it) },
            action = action::accept,
        )
    }

    fun addLearned(
        literals: IntArray,
        lbd: Int,
        permanent: Boolean,
        origin: Int,
    ): Int {
        state.learned.lifecycle.note(LearnedKind.Clause, LearnedStage.Constructed)
        state.learned.lifecycle.note(LearnedKind.Clause, LearnedStage.Admitted)
        val numBools = state.problem.numBoolVars
        var initialStage = LearnedRowStage.PURE_BOOL
        for (literal in literals) {
            state.work++
            if (Lit.variable(literal) >= numBools) {
                initialStage = 0
                break
            }
        }
        val learnedIndex = state.learned.size
        val newFid = state.baseFactorCount + learnedIndex
        state.work += payloads.admissionWorkAt(learnedIndex, literals.size)
        payloads.addAt(learnedIndex, literals)
        ensureWatchSlots(learnedIndex)
        state.checkBindingCurrent()
        val rows = state.learned.store
        state.work += rows.admissionWork + 1L
        check(state.nextLearnedAdmissionKey < Long.MAX_VALUE)
        rows.add(FlatLearnedClausePropagator, initialStage, lbd, permanent, origin, state.nextLearnedAdmissionKey++)
        state.work += state.learned.trackCapObject(learnedIndex, permanent)
        if (literals.size == 2) state.learned.binaryClauseCount++
        if (literals.size <= 1) {
            learnedUnits.add(learnedIndex)
            unitsPending = true
            hasNonRootUnits = true
            unitCursor = 0
        } else {
            installInitialWatches(learnedIndex, literals)
        }
        return newFid
    }

    private fun installInitialWatches(learnedIndex: Int, literals: IntArray) {
        val len = literals.size
        var w0 = 0
        var w1 = 1
        if (len > 2) {
            selectTwoWatches(
                literals = literals,
                start = 0,
                len = len,
                isFalse = { evalLit(it) == LIT_FALSE },
                levelOf = ::litLevel,
            ) { first, second, _ ->
                w0 = first
                w1 = second
            }
        }
        watch0[learnedIndex] = w0
        watch1[learnedIndex] = w1
        val binary = len == 2
        addWatch(literals[w0], learnedIndex, literals[w1], binary)
        addWatch(literals[w1], learnedIndex, literals[w0], binary)
    }

    fun deferAttachment(learnedIndex: Int) {
        if (learnedIndex !in 0 until state.learned.size || state.learned.retiredOf(learnedIndex)) return
        val len = literalCountOf(learnedIndex)
        if (len <= 1) {
            unitsPending = true
            hasNonRootUnits = true
            unitCursor = 0
            return
        }
        if (state.learned.hasStage(learnedIndex, LearnedRowStage.PENDING_ATTACH)) return
        state.learned.addStage(learnedIndex, LearnedRowStage.PENDING_ATTACH)
        pendingAttach.add(learnedIndex)
    }

    fun activatePending() {
        val learned = state.learned
        while (pendingAttach.isNotEmpty) {
            val learnedIndex = pendingAttach.ids[pendingAttach.head++]
            if (learnedIndex !in 0 until learned.size || learned.retiredOf(learnedIndex)) continue
            learned.clearStage(learnedIndex, LearnedRowStage.PENDING_ATTACH)
            enqueueRecheck(learnedIndex)
        }
        pendingAttach.clear()
        if (unitsPending) {
            unitsPending = false
            unitsActive = true
        }
    }

    fun deferUnfired() {
        val learned = state.learned
        while (rechecks.isNotEmpty) {
            val learnedIndex = rechecks.ids[rechecks.head++]
            if (learnedIndex !in 0 until learned.size || learned.retiredOf(learnedIndex)) continue
            rechecks.clearQueued(learned.rows, learnedIndex)
            deferAttachment(learnedIndex)
        }
        rechecks.clear()
        if (unitsActive) {
            unitsActive = false
            unitsPending = true
        }
    }

    fun enqueueRecheck(learnedIndex: Int) {
        if (learnedIndex !in 0 until state.learned.size || state.learned.retiredOf(learnedIndex)) return
        if (literalCountOf(learnedIndex) <= 1) {
            unitsActive = true
            unitCursor = 0
            return
        }
        rechecks.enqueue(state.learned.rows, learnedIndex)
    }

    private fun markMismatchedLevelPin(learnedIndex: Int) {
        rechecks.markMismatchedLevelPin(state.learned.rows, learnedIndex)
    }

    fun onRootPinRetracted(fid: Int) {
        if (learnedUnits.size > 0) {
            hasNonRootUnits = true
            unitsPending = true
            unitCursor = 0
        }
        val index = fid - state.baseFactorCount
        if (!isFlatClause(index)) return
        if (state.learned.hasStage(index, LearnedRowStage.PENDING_ATTACH) || literalCountOf(index) <= 1) return
        enqueueRecheck(index)
    }

    fun recheckAfterUndo(fid: Int): Boolean {
        val index = fid - state.baseFactorCount
        if (!isFlatClause(index)) return false
        rechecks.onUndo(
            rows = state.learned.rows,
            index = index,
            canEnqueue = literalCountOf(index) > 1,
            skipStageMask = LearnedRowStage.PENDING_ATTACH or LearnedRowStage.RECHECK_QUEUED,
        )
        return true
    }

    fun onRetraction(newTrailSize: Int, newLevel: Int, mayRetractRoot: Boolean) {
        if (bcpHead > newTrailSize) bcpHead = newTrailSize
        resumeLit = Lit.NONE
        resumeIndex = 0
        unitsActive = false
        if (hasNonRootUnits) {
            unitsPending = true
            unitCursor = 0
        }
        while (atomReasonPinPos.size > 0) {
            val last = atomReasonPinPos.size - 1
            val packed = atomReasonPinPos[last]
            val pinPos = packed ushr 2
            if (pinPos < newTrailSize) break
            val lazy = (packed and 1) != 0
            val isRootPin = (packed and 2) != 0
            val idx = atomReasonIndex[last]
            atomReasonPinPos.truncateTo(last)
            atomReasonIndex.truncateTo(last)
            if (lazy) liveLazyAtomReasons--
            val fid = state.baseFactorCount + idx
            state.noteLearnedBoolReason(fid, -1)
            if (mayRetractRoot && isRootPin) onRootPinRetracted(fid)
            recheckAfterUndo(fid)
        }
    }

    fun retire(learnedIndex: Int) {
        rechecks.onRetire(state.learned.rows, learnedIndex)
        payloads.withLiveClause(learnedIndex) { slab, start, len ->
            if (len >= 2) {
                watches.markRetired(slab[start + watch0[learnedIndex]])
                watches.markRetired(slab[start + watch1[learnedIndex]])
            }
        }
        payloads.release(learnedIndex)
        retiredCount++
    }

    fun dropRetiredQueues() {
        val learned = state.learned
        learnedUnits.compactRetiredIds(charge = { state.work++ }) { learned.retiredOf(it) }
        hasNonRootUnits = learnedUnits.size > 0
        unitsPending = hasNonRootUnits
        unitsActive = false
        unitCursor = 0

        pendingAttach.compactRetired(charge = { state.work++ }) { learned.retiredOf(it) }
        rechecks.queue.compactRetired(charge = { state.work++ }) { learned.retiredOf(it) }
    }

    fun propagate(
        cancellation: ExecutionControl,
        floor: Int = PROPAGATION_CANCEL_FLOOR,
        cancelIsPause: Boolean = false,
        maxSteps: Int = Int.MAX_VALUE,
    ): IntArray? {
        val pollable = cancellation !== ExecutionControl.Never
        paused = false
        cancelIsPauseMode = cancelIsPause
        stepBudget = maxSteps
        pollFloor = floor
        if (pollable && floor == 0 && cancellation()) {
            paused = true
            if (!cancelIsPause) state.runCancelled = true
            return null
        }
        watchVisits = 0
        return try {
            runPropagate(cancellation, pollable)
        } catch (_: FinitePropagationInterrupted) {
            paused = true
            if (!cancelIsPause) state.runCancelled = true
            null
        }
    }

    private fun shouldPause(cancellation: ExecutionControl, pollable: Boolean, polling: StopPolling?): Boolean {
        val hit = when {
            stepBudget <= 0 -> true
            pollable && watchPollDue(polling) && cancellation() -> {
                if (!cancelIsPauseMode) state.runCancelled = true
                true
            }
            else -> false
        }
        if (hit) paused = true
        return hit
    }

    private fun runPropagate(cancellation: ExecutionControl, pollable: Boolean): IntArray? {
        if (!cancelIsPauseMode && (pendingAttach.isNotEmpty || unitsPending)) activatePending()
        val ready = (!unitsActive || propagateUnits(cancellation, pollable)) &&
            (rechecks.isEmpty || drainRechecks(cancellation, pollable))
        if (!ready) return if (paused || state.runCancelled) null else state.conflictLevels
        if (resumeLit != Lit.NONE) {
            val lit = resumeLit
            val start = resumeIndex
            resumeLit = Lit.NONE
            resumeIndex = 0
            val ok = propagateFalse(lit, cancellation, startIndex = start)
            if (paused || state.runCancelled) return null
            bcpHead++
            if (!ok) return state.conflictLevels
        }
        return drainTrail(cancellation, pollable)
    }

    private fun drainTrail(cancellation: ExecutionControl, pollable: Boolean): IntArray? {
        val trail = state.boolPinOrder
        val assignments = state.assignments
        val atomTruth = state.atoms.truth
        val numBools = state.problem.numBoolVars
        val polling = cancellation.stopPolling
        while (bcpHead < trail.size) {
            if (shouldPause(cancellation, pollable, polling)) return null
            if (stepBudget != Int.MAX_VALUE) stepBudget--
            val v = trail[bcpHead]
            val falseLit = if (v < numBools) {
                if (!assignments.assignedAt(v)) {
                    bcpHead++
                    continue
                }
                Lit.make(v, !assignments.valueAt(v))
            } else {
                val t = atomTruth[v - numBools]
                if (t == 0) {
                    bcpHead++
                    continue
                }
                (v shl 1) or (if (t == 1) 1 else 0)
            }
            val ok = propagateFalse(falseLit, cancellation, startIndex = 0)
            if (paused || state.runCancelled) return null
            bcpHead++
            if (!ok) return state.conflictLevels
        }
        return null
    }

    private fun propagateUnits(cancellation: ExecutionControl, pollable: Boolean): Boolean {
        unitsActive = false
        unitsPending = false
        val polling = cancellation.stopPolling
        val curLevel = state.levelToDecisionVar.size
        var nonRoot = unitCursor > 0 && hasNonRootUnits
        while (unitCursor < learnedUnits.size) {
            if (shouldPause(cancellation, pollable, polling)) {
                if (cancelIsPauseMode) unitsActive = true else unitsPending = true
                hasNonRootUnits = true
                return false
            }
            if (stepBudget != Int.MAX_VALUE) stepBudget--
            val learnedIndex = learnedUnits[unitCursor++]
            if (state.learned.retiredOf(learnedIndex)) continue
            val fid = state.baseFactorCount + learnedIndex
            state.noteLearnedAssertion(fid)
            if (literalCountOf(learnedIndex) == 0) {
                unitCursor = 0
                recordConflict(learnedIndex)
                return false
            }
            val unitLit = payloads.literalAt(learnedIndex, 0)
            when (evalLit(unitLit)) {
                LIT_FALSE -> {
                    unitCursor = 0
                    unitsPending = true
                    hasNonRootUnits = true
                    recordConflict(learnedIndex)
                    return false
                }
                LIT_UNDEF -> {
                    // A unit learned clause holds unconditionally at root (or binding top), so its effective level
                    // is 0; if asserted at a deeper level, `nonRoot` ensures retraction re-asserts it at root.
                    if (!pinUnitRaw(learnedIndex, unitLit, antecedents = null, falseLevel = 0, curLevel = curLevel)) {
                        unitCursor = 0
                        unitsPending = true
                        hasNonRootUnits = true
                        return false
                    }
                    if (curLevel > 0) nonRoot = true
                }
                else -> {
                    if (litLevel(unitLit) > 0) nonRoot = true
                }
            }
        }
        unitCursor = 0
        hasNonRootUnits = nonRoot
        return true
    }

    private fun drainRechecks(cancellation: ExecutionControl, pollable: Boolean): Boolean {
        val polling = cancellation.stopPolling
        val curLevel = state.levelToDecisionVar.size
        while (rechecks.isNotEmpty) {
            if (shouldPause(cancellation, pollable, polling)) return false
            if (stepBudget != Int.MAX_VALUE) stepBudget--
            val learnedIndex = rechecks.ids[rechecks.head]
            if (state.learned.retiredOf(learnedIndex)) {
                rechecks.head++
                continue
            }
            val page = payloads.pageOrNull(learnedIndex)
            if (page == null) {
                rechecks.clearQueued(state.learned.rows, learnedIndex)
                rechecks.head++
                continue
            }
            state.noteLearnedAssertion(state.baseFactorCount + learnedIndex)
            val pSlot = learnedIndex and ClausePages.PAGE_MASK
            val slab = page.slab
            val start = page.offsets[pSlot]
            val len = page.lengths[pSlot]
            evaluateClauseSlice(
                literals = slab,
                start = start,
                len = len,
                truth = { lit ->
                    when (evalLit(lit)) {
                        LIT_TRUE -> 1
                        LIT_FALSE -> 0
                        else -> -1
                    }
                },
                levelOf = ::litLevel,
            ) { open, unitLit, unitIdx, maxFalseLevel, secondFalseLevel ->
                rechecks.clearQueued(state.learned.rows, learnedIndex)
                rechecks.head++
                if (open == 0) {
                    if (len >= 2 && secondFalseLevel < curLevel) enqueueRecheck(learnedIndex)
                    recordConflict(learnedIndex)
                    return false
                }
                if (open == 1) {
                    val ok = if (len == 2) {
                        val otherLit = slab[start + (if (unitIdx == 0) 1 else 0)]
                        pinUnitBinary(learnedIndex, unitLit, otherLit, maxFalseLevel, curLevel)
                    } else {
                        pinUnitClause(learnedIndex, unitLit, slab, start, len, minOf(maxFalseLevel, curLevel), curLevel)
                    }
                    if (!ok) return false
                }
            }
        }
        rechecks.clear()
        return true
    }

    @Suppress("ReturnCount") // Hot 2WL sweep returns directly on cancellation, binary conflict, and n-ary conflict.
    private fun propagateFalse(falseLit: Int, cancellation: ExecutionControl, startIndex: Int): Boolean {
        val watchLists = watches.lists
        if (falseLit >= watchLists.size) return true
        var size = watches.sizes[falseLit]
        if (size == 0) return true
        val list = watchLists[falseLit] ?: return true
        val hasRetired = watches.hasRetired(falseLit)
        val pollable = cancellation !== ExecutionControl.Never
        val polling = cancellation.stopPolling
        val learned = state.learned
        val falseLitLevel = litLevel(falseLit)
        val curLevel = state.levelToDecisionVar.size
        var wi = startIndex
        var localWork = 0L
        while (wi < size) {
            if (stepBudget <= 0 || (pollable && watchPollDue(polling))) {
                state.work += localWork
                localWork = 0L
                if (stepBudget <= 0 || cancellation()) {
                    watches.sizes[falseLit] = size
                    watches.resetCleanupIfActive(falseLit)
                    resumeLit = falseLit
                    resumeIndex = wi
                    paused = true
                    if (!cancelIsPauseMode && stepBudget > 0) state.runCancelled = true
                    return false
                }
            }
            if (stepBudget != Int.MAX_VALUE) stepBudget--
            val entry = list[wi]
            val learnedIndex = watchPostingClause(entry)
            if (hasRetired && learned.retiredBit(learnedIndex)) {
                list[wi] = list[--size]
                localWork += 2L
                continue
            }
            val blocker = watchPostingBlocker(entry)
            val blockerTruth = evalLit(blocker) { localWork += it }
            if (blockerTruth == LIT_TRUE) {
                wi++
                continue
            }
            if (watchPostingIsBinary(entry)) {
                state.work += localWork + 1L
                localWork = 0L
                watches.sizes[falseLit] = size
                if (blockerTruth == LIT_FALSE) {
                    recordConflict(learnedIndex)
                    return false
                }
                if (!pinUnitBinary(learnedIndex, blocker, falseLit, falseLitLevel, curLevel)) return false
                wi++
                continue
            }
            val page = payloads.pageFor(learnedIndex)
            val pSlot = learnedIndex and ClausePages.PAGE_MASK
            val slab = page.slab
            val start = page.offsets[pSlot]
            val len = page.lengths[pSlot]
            val i0 = watch0[learnedIndex]
            val i1 = watch1[learnedIndex]
            val slot0IsFalse = slab[start + i0] == falseLit
            val lIdx = if (slot0IsFalse) i0 else i1
            val otherIdx = if (slot0IsFalse) i1 else i0
            val otherLit = slab[start + otherIdx]
            val otherTruth = if (otherLit == blocker) blockerTruth else {
                evalLit(otherLit) { localWork += it }
            }
            if (otherTruth == LIT_TRUE) {
                list[wi] = packWatchPosting(otherLit, learnedIndex, binary = false)
                wi++
                continue
            }
            // Only nonbinary postings reach this scan. The cursor starts at 2 and wraps on each move.
            val replacement = findCircularWatchReplacement(
                literals = slab,
                start = start,
                len = len,
                watchA = lIdx,
                watchB = otherIdx,
                scanStart = page.scan[pSlot],
            ) { cand -> evalLit(cand) { localWork += it } == LIT_FALSE }
            if (replacement >= 0) {
                page.scan[pSlot] = if (replacement + 1 == len) 0 else replacement + 1
                if (slot0IsFalse) watch0[learnedIndex] = replacement else watch1[learnedIndex] = replacement
                val newLit = slab[start + replacement]
                list[wi] = list[--size]
                watches.sizes[falseLit] = size
                watches.resetCleanupIfActive(falseLit)
                state.work += localWork
                localWork = 0L
                addWatch(newLit, learnedIndex, otherLit, binary = false)
                continue
            }
            state.work += localWork + 1L
            localWork = 0L
            watches.sizes[falseLit] = size
            if (otherTruth == LIT_FALSE) {
                recordConflict(learnedIndex)
                return false
            }
            val level = watchedFalseLevel(slab, start, len, lIdx, otherIdx, falseLitLevel, curLevel)
            if (!pinUnitClause(learnedIndex, otherLit, slab, start, len, level, curLevel)) return false
            wi++
        }
        watches.sizes[falseLit] = size
        state.work += localWork
        if (hasRetired && startIndex == 0) watches.clearRetired(falseLit)
        watches.resetCleanupIfActive(falseLit)
        return true
    }

    private fun pinUnitBinary(
        learnedIndex: Int,
        unitLit: Int,
        falseLit: Int,
        falseLitLevel: Int,
        curLevel: Int,
    ): Boolean {
        val unitVar = Lit.variable(unitLit)
        val antecedents = if (unitVar >= state.problem.numBoolVars &&
            minOf(falseLitLevel, curLevel) > state.bindingTop
        ) intArrayOf(falseLit) else null
        return pinUnitRaw(learnedIndex, unitLit, antecedents, falseLitLevel, curLevel)
    }

    private fun watchedFalseLevel(
        slab: IntArray,
        start: Int,
        len: Int,
        lIdx: Int,
        otherIdx: Int,
        falseLitLevel: Int,
        curLevel: Int,
    ): Int {
        if (falseLitLevel >= curLevel) return curLevel
        var max = falseLitLevel
        for (k in 0 until len) {
            if (k == lIdx || k == otherIdx) continue
            max = maxOf(max, litLevel(slab[start + k]))
            if (max >= curLevel) return curLevel
        }
        return max
    }

    private fun pinUnitClause(
        learnedIndex: Int,
        unitLit: Int,
        slab: IntArray,
        start: Int,
        len: Int,
        maxFalseLevel: Int,
        curLevel: Int,
    ): Boolean {
        val unitVar = Lit.variable(unitLit)
        val antecedents = if (unitVar < state.problem.numBoolVars) {
            null
        } else buildAtomAntecedents(learnedIndex, unitLit, slab, start, len, maxFalseLevel)
        return pinUnitRaw(learnedIndex, unitLit, antecedents, maxFalseLevel, curLevel)
    }

    private fun buildAtomAntecedents(
        learnedIndex: Int,
        unitLit: Int,
        slab: IntArray,
        start: Int,
        len: Int,
        maxFalseLevel: Int,
    ): IntArray? {
        if (maxFalseLevel <= state.bindingTop || len <= 1) return null
        if (!state.undoLogging || len <= FLAT_CLAUSE_EAGER_ATOM_REASON_MAX_LEN) {
            val out = IntArray(len - 1)
            var w = 0
            for (k in 0 until len) {
                val lit = slab[start + k]
                if (lit != unitLit && w < out.size) out[w++] = lit
            }
            return if (w == out.size) out else out.copyOf(w)
        }
        // Lazy marker: constant 6-int allocation regardless of clause length; materialized only if conflict walks it.
        state.currentLevel = maxFalseLevel
        return state.flatClauseReason(learnedIndex, Lit.variable(unitLit))
    }

    private fun pinUnitRaw(
        learnedIndex: Int,
        unitLit: Int,
        antecedents: IntArray?,
        falseLevel: Int,
        curLevel: Int,
    ): Boolean {
        val fid = state.baseFactorCount + learnedIndex
        state.currentFactor = fid
        state.currentLevel = minOf(falseLevel, curLevel)
        val unitVar = Lit.variable(unitLit)
        val pos = Lit.isPositive(unitLit)
        if (unitVar < state.problem.numBoolVars) {
            if (!state.pinBoolImpl(unitVar, pos, antecedents = null)) {
                recordConflict(learnedIndex)
                return false
            }
            if (falseLevel < curLevel) markMismatchedLevelPin(learnedIndex)
            return true
        }
        val atomId = unitVar - state.problem.numBoolVars
        val pinPos = state.boolPinOrder.size
        if (!state.pinAtomLit(atomId, pos, antecedents)) {
            recordConflict(learnedIndex)
            return false
        }
        if (state.boolPinOrder.size > pinPos) {
            val lazy = isLazyReason(antecedents)
            val isRootPin = state.currentLevel == 0
            atomReasonPinPos.add((pinPos shl 2) or (if (lazy) 1 else 0) or (if (isRootPin) 2 else 0))
            atomReasonIndex.add(learnedIndex)
            if (lazy) liveLazyAtomReasons++
            state.noteLearnedUse(fid)
            state.noteLearnedBoolReason(fid, 1)
        }
        if (falseLevel < curLevel) markMismatchedLevelPin(learnedIndex)
        return true
    }

    private fun recordConflict(learnedIndex: Int) {
        val fid = state.baseFactorCount + learnedIndex
        state.conflictSeedFactors.add(fid)
        state.noteLearnedAssertion(fid)
        state.noteLearnedUse(fid)
        state.currentFactor = fid
        state.nativeConflictClause = -1
        state.nativeConflictReason = null
        state.nativeCutoffConflict = false
        state.nativeConflictPbRow = -1
        state.generalConflictClause = learnedIndex
        state.conflictLevels = if (fillClauseSlice(learnedIndex, reasonSlice)) {
            state.distinctLevels(reasonSlice.end - reasonSlice.start) { k ->
                litLevel(reasonSlice.data[reasonSlice.start + k])
            }
        } else {
            emptyIntArray()
        }
    }

    private fun litLevel(lit: Int): Int {
        val v = lit ushr 1
        val numBools = state.problem.numBoolVars
        return if (v < numBools) {
            state.booleanReasons.levelAt(v)
        } else {
            state.atomLevelForConflict(v - numBools)
        }
    }

    private fun evalLit(lit: Int): Int = evalLit(lit) { state.work += it }

    // Unboxed literal truth: LIT_UNDEF (0), LIT_TRUE (1), or LIT_FALSE (2).
    private inline fun evalLit(lit: Int, charge: (Long) -> Unit): Int {
        val v = lit ushr 1
        val neg = lit and 1
        val numBools = state.problem.numBoolVars
        if (v < numBools) {
            charge(1L)
            val assignments = state.assignments
            return if (!assignments.assignedAt(v)) {
                LIT_UNDEF
            } else if (assignments.valueAt(v) == (neg == 0)) LIT_TRUE else LIT_FALSE
        }
        charge(2L)
        return evalAtomLit(v - numBools, neg)
    }

    private fun evalAtomLit(atomId: Int, neg: Int): Int {
        val atoms = state.atoms
        val cached = atoms.truth[atomId]
        val raw = if (cached != 0) {
            cached
        } else {
            val d = state.intDomains[atoms.intVar[atomId]]
            val k = atoms.threshold[atomId]
            when (atoms.kind[atomId]) {
                AtomKind.GE -> if (d.min >= k) 1 else if (d.max < k) 2 else 0
                AtomKind.LE -> if (d.max <= k) 1 else if (d.min > k) 2 else 0
                AtomKind.EQ -> if (d.min == d.max && d.min == k) 1 else if (k !in d) 2 else 0
            }
        }
        return if (raw == 0) LIT_UNDEF else if ((raw == 1) == (neg == 0)) LIT_TRUE else LIT_FALSE
    }

    fun forEachReferencedRow(count: Int, visit: () -> Unit, reference: (Int) -> Unit) {
        for (i in 0 until atomReasonIndex.size) {
            visit()
            val idx = atomReasonIndex[i]
            if (idx in 0 until count) reference(idx)
        }
        pendingAttach.forEachPending(visit) { idx ->
            if (idx in 0 until count && !state.learned.retiredOf(idx) &&
                !state.learned.hasStage(idx, LearnedRowStage.CONSUMED)
            ) reference(idx)
        }
        rechecks.queue.forEachPending(visit) { idx ->
            if (idx in 0 until count && !state.learned.retiredOf(idx)) reference(idx)
        }
    }

    fun sweepRetired(budget: ReclamationPreparation) {
        val learned = state.learned
        watches.sweepRetired(retiredCount, budget) { learned.retiredBit(it) }
    }

    fun prepareRemap(budget: ReclamationPreparation, retained: BooleanArray) {
        payloads.prepareRemap(budget)
        payloads.prepareRetainedRemap(budget, retained)
        budget.atomic(watches.lists.size.toLong() * 2L + watch0.size.toLong() * 2L + 8L)
        watches.prepareRemap(budget)
        for (column in listOf(learnedUnits, pendingAttach.ids, rechecks.ids, atomReasonPinPos, atomReasonIndex)) {
            budget.atomicCopy(column)
        }
        if (liveLazyAtomReasons > 0) {
            var holeReasons = 0L
            state.boundHistory.forEachHoleReason { holeReasons++ }
            budget.atomic(
                (state.atoms.ant.size.toLong() + state.atoms.undoAnt.size + state.intMinAntecedents.size * 2L +
                    state.undo.size * 2L + holeReasons) * 2L + 16L,
            )
        }
    }

    // Compacts flat payloads, watch lists, queues, and reason trail during `forgetLearnedClauses`,
    // called after `learned.store` has been compacted to `newCount`.
    fun remap(remap: IntArray, newCount: Int) {
        val retiredSurvivors = state.learned.retiredCount > 0
        payloads.compactRemap(remap, newCount, charge = { state.work += it }) { from, to ->
            if (from < watch0.size && to < watch0.size) {
                watch0[to] = watch0[from]
                watch1[to] = watch1[from]
            }
        }
        if (watch0.size > LEARNED_POLICY_INITIAL_ROWS && newCount * FLAT_WATCH_TRIM_DIVISOR < watch0.size) {
            val targetCap = maxOf(newCount, LEARNED_POLICY_INITIAL_ROWS)
            watch0 = watch0.copyOf(targetCap)
            watch1 = watch1.copyOf(targetCap)
            state.work += targetCap * 2L
        }

        watches.remap(remap, retiredSurvivors) { state.work += it }

        pendingAttach.remap(remap, charge = { state.work++ }) { !state.learned.retiredOf(it) }
        rechecks.queue.remap(remap, charge = { state.work++ }) { !state.learned.retiredOf(it) }

        learnedUnits.clear()
        rechecks.mismatchedLevelPins = 0
        retiredCount = 0
        for (i in 0 until newCount) {
            state.work++
            if (state.learned.store[i] !== FlatLearnedClausePropagator) continue
            if (state.learned.retiredOf(i)) {
                retiredCount++
                continue
            }
            if (literalCountOf(i) <= 1) learnedUnits.add(i)
            if (state.learned.hasStage(i, LearnedRowStage.MISMATCHED_LEVEL_PIN)) {
                rechecks.mismatchedLevelPins++
            }
        }
        hasNonRootUnits = learnedUnits.size > 0
        unitCursor = 0

        for (i in 0 until atomReasonIndex.size) {
            state.work++
            val next = remap[atomReasonIndex[i]]
            check(next >= 0) { "compaction dropped a flat learned clause referenced by a live atom pin" }
            atomReasonIndex[i] = next
        }
        if (liveLazyAtomReasons > 0) remapLiveLazyAtomReasons(remap)

        for (column in listOf(learnedUnits, pendingAttach.ids, rechecks.ids, atomReasonPinPos, atomReasonIndex)) {
            state.work += column.learnedTrimmingWork
            column.trim()
        }
    }

    private inline fun forEachLiveAtomReason(action: (IntArray?) -> Unit) {
        val atoms = state.atoms
        for (i in atoms.ant.indices) {
            state.work++
            action(atoms.ant[i])
        }
        for (i in atoms.undoAnt.indices) {
            state.work++
            action(atoms.undoAnt[i])
        }
        for (i in state.intMinAntecedents.indices) {
            state.work++
            action(state.intMinAntecedents[i])
            action(state.intMaxAntecedents[i])
        }
        val undo = state.undo
        for (i in 0 until undo.size) {
            if (undo.tagAt(i) == 1) {
                state.work++
                action(undo.minAnt[i])
                action(undo.maxAnt[i])
            }
        }
        state.boundHistory.forEachHoleReason { reason ->
            state.work++
            action(reason)
        }
    }

    private fun remapLiveLazyAtomReasons(remap: IntArray) {
        // Two-pass encoding handles aliased marker arrays (shared across `atoms.ant`, `intMinAntecedents`,
        // `undo`, and `boundHistory`) so each array is remapped strictly once without allocating a visited set.
        val base = state.baseFactorCount
        forEachLiveAtomReason { stageRemapLearnedLazyMarker(it, remap, base) }
        forEachLiveAtomReason { finishRemapLearnedLazyMarker(it) }
        state.lazyReasonMemo.clear()
    }

    // Internal test/inspection helpers.
    internal fun watchPostingSize(lit: Int): Int = watches.postingSize(lit)
    internal fun watchBackingCapacity(lit: Int): Int = watches.backingCapacity(lit)

    internal companion object {
        private const val LIT_UNDEF = 0
        private const val LIT_TRUE = 1
        private const val LIT_FALSE = 2
    }
}
