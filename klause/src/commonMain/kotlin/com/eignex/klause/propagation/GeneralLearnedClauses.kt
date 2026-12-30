package com.eignex.klause.propagation

import com.eignex.klause.ir.Lit
import com.eignex.klause.solver.search.LearnedKind
import com.eignex.klause.solver.search.LearnedStage
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.StopPolling
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.arrays.emptyLongArray
import com.eignex.util.collections.IntArrayList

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
// bound/equality atoms. Literals live in immutable paged slabs (`NativeLearnedPayloads`), watched positions live in
// parallel `watch0`/`watch1` arrays, and postings pack `(blocker, binaryFlag, learnedIndex)` into a single `Long` per
// watch without hash maps, per-clause propagator objects, or factor-queue dispatch.
internal class GeneralLearnedClauses(private val state: PropagationState) {

    private val payloads = NativeLearnedPayloads(state, trackScan = true)
    private var watch0: IntArray = emptyIntArray()
    private var watch1: IntArray = emptyIntArray()

    // Flat watch lists indexed directly by unified literal id (`0 until 2 * numBoolVars` for Booleans,
    // `>= 2 * numBoolVars` for integer atoms). Grown on demand as atoms materialize.
    private var watchLists: Array<LongArray?> = emptyArray()
    private var watchSizes: IntArray = emptyIntArray()
    private var watchHasRetired: LongArray = emptyLongArray()

    // Deferred attachments (imported/unfired len >= 2 clauses waiting for the next fixpoint to evaluate them).
    private val pendingAttach = IntArrayList()
    private var pendingAttachHead = 0

    // Clauses queued for evaluation in the current fixpoint (freshly added, activated imports, or retracted pins).
    private val rechecks = IntArrayList()
    private var recheckHead = 0
    private var mismatchedLevelPins = 0

    // Unit clauses (len == 1) re-evaluated on retraction whenever any unit sits above root.
    private val learnedUnits = IntArrayList()
    private var unitsPending = false
    private var unitsActive = false
    private var hasNonRootUnits = false
    private var unitCursor = 0

    // Trail of active integer-atom pins made by flat clauses: `atomReasonPinPos[k]` packs
    // `(pinPos shl 2) | (rootBit shl 1) | lazyBit` and `atomReasonIndex[k]` holds `learnedIndex`. Keeps
    // `GeneralLearnedRows.BOOL_REASONS` exact for both Boolean and atom reasons so cap-window retirement stays O(1).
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

    // Incremental watch-cleanup cursor for `sweepRetired`.
    private var retiredCount = 0
    private var watchCleanupLit = 0
    private var watchCleanupIndex = 0
    private var watchCleanupEpoch = -1
    private var watchCleanupListEpoch = 0

    private val reasonSlice = ReasonSlice()

    val pendingAttachmentCount: Int
        get() = pendingAttach.size - pendingAttachHead

    val hasPendingUnits: Boolean
        get() = unitsPending || unitsActive

    val referenceScanWork: Long
        get() = atomReasonIndex.size.toLong() + pendingAttachmentCount + (rechecks.size - recheckHead)

    val hasRootFixpointWork: Boolean
        get() = unitsActive ||
            recheckHead < rechecks.size ||
            resumeLit != Lit.NONE ||
            bcpHead < state.boolPinOrder.size

    val hasPending: Boolean
        get() = pendingAttachHead < pendingAttach.size ||
            recheckHead < rechecks.size ||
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

    private fun packWatch(learnedIndex: Int, blocker: Int, binary: Boolean): Long =
        (blocker.toLong() shl 32) or (learnedIndex.toLong() and 0x7FFFFFFFL) or
            (if (binary) BINARY_FLAG else 0L)

    private fun ensureWatchCapacity(lit: Int) {
        if (lit < watchLists.size) return
        val oldCap = watchLists.size
        var newCap = if (oldCap == 0) FLAT_WATCH_DIRECTORY_INITIAL_CAPACITY else oldCap
        while (newCap <= lit) newCap = if (newCap > Int.MAX_VALUE / 2) lit + 1 else newCap * 2
        state.work += newCap
        watchLists = watchLists.copyOf(newCap)
        watchSizes = watchSizes.copyOf(newCap)
        val words = (newCap + 63) ushr 6
        if (words > watchHasRetired.size) watchHasRetired = watchHasRetired.copyOf(words)
    }

    private fun addWatch(lit: Int, learnedIndex: Int, blocker: Int, binary: Boolean) {
        ensureWatchCapacity(lit)
        val size = watchSizes[lit]
        var arr = watchLists[lit]
        if (arr == null) {
            arr = LongArray(FLAT_WATCH_INITIAL_CAPACITY)
            watchLists[lit] = arr
            state.work += FLAT_WATCH_INITIAL_CAPACITY
        } else if (size == arr.size) {
            val next = arr.size * 2
            arr = arr.copyOf(next)
            watchLists[lit] = arr
            state.work += next
        }
        arr[size] = packWatch(learnedIndex, blocker, binary)
        watchSizes[lit] = size + 1
        state.work++
    }

    private fun markWatchRetired(lit: Int) {
        if (lit !in 0 until watchLists.size || watchSizes[lit] == 0) return
        val word = lit ushr 6
        watchHasRetired[word] = watchHasRetired[word] or (1L shl lit)
    }

    private fun watchRetiredBit(lit: Int): Boolean {
        val word = lit ushr 6
        return word < watchHasRetired.size && (watchHasRetired[word] and (1L shl lit)) != 0L
    }

    private fun clearWatchRetired(lit: Int) {
        val word = lit ushr 6
        if (word < watchHasRetired.size) {
            watchHasRetired[word] = watchHasRetired[word] and (1L shl lit).inv()
        }
    }

    fun isFlatClause(learnedIndex: Int): Boolean =
        learnedIndex in 0 until state.learned.size &&
            !state.learned.retiredOf(learnedIndex) &&
            state.learned.store[learnedIndex] === FlatLearnedClausePropagator

    fun literalCountOf(learnedIndex: Int): Int =
        if (learnedIndex in 0 until payloads.size) payloads.length(learnedIndex) else 0

    fun literalOf(learnedIndex: Int, k: Int): Int = payloads.literalAt(learnedIndex, k)

    fun literalsCopy(learnedIndex: Int): IntArray = payloads[learnedIndex]

    fun fillClauseSlice(learnedIndex: Int, out: ReasonSlice): Boolean {
        if (learnedIndex !in 0 until payloads.size) return false
        val page = payloads.pageOrNull(learnedIndex) ?: return false
        val slot = learnedIndex and NativeLearnedPayloads.PAGE_MASK
        val len = if (slot < page.lengths.size) page.lengths[slot] else 0
        if (len == 0) return false
        val start = page.offsets[slot]
        return out.cover(page.slab, start, start + len)
    }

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

    fun forEachBinaryPartner(lit: Int, action: (other: Int) -> Unit) {
        if (lit !in 0 until watchLists.size) return
        val size = watchSizes[lit]
        if (size == 0) return
        val list = watchLists[lit] ?: return
        val learned = state.learned
        for (i in 0 until size) {
            state.work++
            state.finiteWork.check()
            val entry = list[i]
            val raw = entry.toInt()
            if (raw >= 0) continue
            val learnedIndex = raw and Int.MAX_VALUE
            if (learned.retiredBit(learnedIndex)) continue
            action((entry ushr 32).toInt())
        }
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
        var initialStage = PURE_BOOL_STAGE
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
        val w0: Int
        val w1: Int
        if (len == 2) {
            w0 = 0
            w1 = 1
        } else {
            var first = -1
            var second = -1
            for (k in 0 until len) {
                val lit = literals[k]
                state.work += litWork(lit)
                if (evalLit(lit) != LIT_FALSE) {
                    if (first < 0) first = k
                    else {
                        second = k
                        break
                    }
                }
            }
            if (first < 0) {
                w0 = highestLevelLiteral(literals, 0, len, excluded = -1)
                w1 = highestLevelLiteral(literals, 0, len, excluded = w0)
            } else {
                w0 = first
                w1 = if (second >= 0) second else highestLevelLiteral(literals, 0, len, excluded = w0)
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
        val stages = state.learned.store[learnedIndex, GeneralLearnedRows.STAGES]
        if (stages and PENDING_ATTACH_STAGE != 0) return
        state.learned.store[learnedIndex, GeneralLearnedRows.STAGES] = stages or PENDING_ATTACH_STAGE
        pendingAttach.add(learnedIndex)
    }

    fun activatePending() {
        val learned = state.learned
        while (pendingAttachHead < pendingAttach.size) {
            val learnedIndex = pendingAttach[pendingAttachHead++]
            if (learnedIndex !in 0 until learned.size || learned.retiredOf(learnedIndex)) continue
            val stages = learned.store[learnedIndex, GeneralLearnedRows.STAGES]
            if (stages and PENDING_ATTACH_STAGE != 0) {
                learned.store[learnedIndex, GeneralLearnedRows.STAGES] = stages and PENDING_ATTACH_STAGE.inv()
            }
            enqueueRecheck(learnedIndex)
        }
        pendingAttach.clear()
        pendingAttachHead = 0
        if (unitsPending) {
            unitsPending = false
            unitsActive = true
        }
    }

    fun deferUnfired() {
        val learned = state.learned
        while (recheckHead < rechecks.size) {
            val learnedIndex = rechecks[recheckHead++]
            if (learnedIndex !in 0 until learned.size || learned.retiredOf(learnedIndex)) continue
            clearRecheckBit(learnedIndex)
            deferAttachment(learnedIndex)
        }
        rechecks.clear()
        recheckHead = 0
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
        val stages = state.learned.store[learnedIndex, GeneralLearnedRows.STAGES]
        if (stages and RECHECK_QUEUED_STAGE != 0) return
        state.learned.store[learnedIndex, GeneralLearnedRows.STAGES] = stages or RECHECK_QUEUED_STAGE
        rechecks.add(learnedIndex)
    }

    private fun markMismatchedLevelPin(learnedIndex: Int) {
        val stages = state.learned.store[learnedIndex, GeneralLearnedRows.STAGES]
        if (stages and MISMATCHED_LEVEL_PIN_STAGE == 0) {
            state.learned.store[learnedIndex, GeneralLearnedRows.STAGES] = stages or MISMATCHED_LEVEL_PIN_STAGE
            mismatchedLevelPins++
        }
    }

    fun onRootPinRetracted(fid: Int) {
        if (learnedUnits.size > 0) {
            hasNonRootUnits = true
            unitsPending = true
            unitCursor = 0
        }
        val index = fid - state.baseFactorCount
        if (!isFlatClause(index)) return
        val stages = state.learned.store[index, GeneralLearnedRows.STAGES]
        if (stages and PENDING_ATTACH_STAGE != 0 || literalCountOf(index) <= 1) return
        enqueueRecheck(index)
    }

    fun recheckAfterUndo(fid: Int): Boolean {
        val index = fid - state.baseFactorCount
        if (!isFlatClause(index)) return false
        if (mismatchedLevelPins == 0) return true
        val stages = state.learned.store[index, GeneralLearnedRows.STAGES]
        if (stages and MISMATCHED_LEVEL_PIN_STAGE == 0) return true
        mismatchedLevelPins--
        val cleared = stages and MISMATCHED_LEVEL_PIN_STAGE.inv()
        if (cleared and (PENDING_ATTACH_STAGE or RECHECK_QUEUED_STAGE) != 0 || literalCountOf(index) <= 1) {
            state.learned.store[index, GeneralLearnedRows.STAGES] = cleared
            return true
        }
        state.learned.store[index, GeneralLearnedRows.STAGES] = cleared or RECHECK_QUEUED_STAGE
        rechecks.add(index)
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
        val stages = state.learned.store[learnedIndex, GeneralLearnedRows.STAGES]
        if (stages and MISMATCHED_LEVEL_PIN_STAGE != 0) {
            mismatchedLevelPins--
            state.learned.store[learnedIndex, GeneralLearnedRows.STAGES] = stages and MISMATCHED_LEVEL_PIN_STAGE.inv()
        }
        val page = payloads.pageOrNull(learnedIndex)
        if (page != null) {
            val slot = learnedIndex and NativeLearnedPayloads.PAGE_MASK
            val len = if (slot < page.lengths.size) page.lengths[slot] else 0
            if (len >= 2) {
                val start = page.offsets[slot]
                markWatchRetired(page.slab[start + watch0[learnedIndex]])
                markWatchRetired(page.slab[start + watch1[learnedIndex]])
            }
        }
        payloads.release(learnedIndex)
        retiredCount++
    }

    fun dropRetiredQueues() {
        val learned = state.learned
        var kept = 0
        for (i in 0 until learnedUnits.size) {
            state.work++
            if (!learned.retiredOf(learnedUnits[i])) learnedUnits[kept++] = learnedUnits[i]
        }
        learnedUnits.truncateTo(kept)
        hasNonRootUnits = learnedUnits.size > 0
        unitsPending = hasNonRootUnits
        unitsActive = false
        unitCursor = 0

        var pending = 0
        for (i in pendingAttachHead until pendingAttach.size) {
            state.work++
            if (!learned.retiredOf(pendingAttach[i])) pendingAttach[pending++] = pendingAttach[i]
        }
        pendingAttach.truncateTo(pending)
        pendingAttachHead = 0

        var queued = 0
        for (i in recheckHead until rechecks.size) {
            state.work++
            if (!learned.retiredOf(rechecks[i])) rechecks[queued++] = rechecks[i]
        }
        rechecks.truncateTo(queued)
        recheckHead = 0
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
        if (!cancelIsPauseMode && (pendingAttachHead < pendingAttach.size || unitsPending)) activatePending()
        val ready = (!unitsActive || propagateUnits(cancellation, pollable)) &&
            (recheckHead >= rechecks.size || drainRechecks(cancellation, pollable))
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
            state.work += litWork(unitLit)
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
        while (recheckHead < rechecks.size) {
            if (shouldPause(cancellation, pollable, polling)) return false
            if (stepBudget != Int.MAX_VALUE) stepBudget--
            val learnedIndex = rechecks[recheckHead]
            if (state.learned.retiredOf(learnedIndex)) {
                recheckHead++
                continue
            }
            val page = payloads.pageOrNull(learnedIndex)
            if (page == null) {
                clearRecheckBit(learnedIndex)
                recheckHead++
                continue
            }
            state.noteLearnedAssertion(state.baseFactorCount + learnedIndex)
            val pSlot = learnedIndex and NativeLearnedPayloads.PAGE_MASK
            val slab = page.slab
            val start = page.offsets[pSlot]
            val len = page.lengths[pSlot]
            var unitLit = Lit.NONE
            var unitIdx = -1
            var open = 0
            var maxFalseLevel = 0
            var secondFalseLevel = 0
            for (k in 0 until len) {
                val lit = slab[start + k]
                state.work += litWork(lit)
                when (evalLit(lit)) {
                    LIT_TRUE -> {
                        open = 2
                        break
                    }
                    LIT_UNDEF -> {
                        unitLit = lit
                        unitIdx = k
                        if (++open == 2) break
                    }
                    else -> {
                        val lvl = litLevel(lit)
                        if (lvl >= maxFalseLevel) {
                            secondFalseLevel = maxFalseLevel
                            maxFalseLevel = lvl
                        } else if (lvl > secondFalseLevel) {
                            secondFalseLevel = lvl
                        }
                    }
                }
            }
            clearRecheckBit(learnedIndex)
            recheckHead++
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
                    pinUnitClause(learnedIndex, unitLit, -1, -1, maxFalseLevel, curLevel, secondIsMax = true)
                }
                if (!ok) return false
            }
        }
        rechecks.clear()
        recheckHead = 0
        return true
    }

    private fun clearRecheckBit(learnedIndex: Int) {
        val stages = state.learned.store[learnedIndex, GeneralLearnedRows.STAGES]
        if (stages and RECHECK_QUEUED_STAGE != 0) {
            state.learned.store[learnedIndex, GeneralLearnedRows.STAGES] = stages and RECHECK_QUEUED_STAGE.inv()
        }
    }

    @Suppress("ReturnCount") // Hot 2WL sweep returns directly on cancellation, binary conflict, and n-ary conflict.
    private fun propagateFalse(falseLit: Int, cancellation: ExecutionControl, startIndex: Int): Boolean {
        if (falseLit >= watchLists.size) return true
        var size = watchSizes[falseLit]
        if (size == 0) return true
        val list = watchLists[falseLit] ?: return true
        val hasRetired = watchRetiredBit(falseLit)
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
                    watchSizes[falseLit] = size
                    if (falseLit == watchCleanupLit) watchCleanupIndex = 0
                    resumeLit = falseLit
                    resumeIndex = wi
                    paused = true
                    if (!cancelIsPauseMode && stepBudget > 0) state.runCancelled = true
                    return false
                }
            }
            if (stepBudget != Int.MAX_VALUE) stepBudget--
            val entry = list[wi]
            val raw = entry.toInt()
            val learnedIndex = raw and Int.MAX_VALUE
            if (hasRetired && learned.retiredBit(learnedIndex)) {
                list[wi] = list[--size]
                localWork += 2L
                continue
            }
            val blocker = (entry ushr 32).toInt()
            localWork += litWork(blocker)
            val blockerTruth = evalLit(blocker)
            if (blockerTruth == LIT_TRUE) {
                wi++
                continue
            }
            if (raw < 0) {
                state.work += localWork + 1L
                localWork = 0L
                watchSizes[falseLit] = size
                if (blockerTruth == LIT_FALSE) {
                    recordConflict(learnedIndex)
                    return false
                }
                if (!pinUnitBinary(learnedIndex, blocker, falseLit, falseLitLevel, curLevel)) return false
                wi++
                continue
            }
            val page = payloads.pageFor(learnedIndex)
            val pSlot = learnedIndex and NativeLearnedPayloads.PAGE_MASK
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
                localWork += litWork(otherLit)
                evalLit(otherLit)
            }
            if (otherTruth == LIT_TRUE) {
                if (blocker != otherLit) list[wi] = packWatch(learnedIndex, otherLit, binary = false)
                wi++
                continue
            }
            var scanPos = page.scan[pSlot]
            if (scanPos < 0 || scanPos >= len) scanPos = 0
            var replacement = -1
            var k = scanPos
            var remaining = len
            while (remaining > 0) {
                if (k != lIdx && k != otherIdx) {
                    val cand = slab[start + k]
                    localWork += litWork(cand)
                    if (evalLit(cand) != LIT_FALSE) {
                        replacement = k
                        break
                    }
                }
                if (++k == len) k = 0
                remaining--
            }
            if (replacement >= 0) {
                page.scan[pSlot] = if (replacement + 1 == len) 0 else replacement + 1
                if (slot0IsFalse) watch0[learnedIndex] = replacement else watch1[learnedIndex] = replacement
                val newLit = slab[start + replacement]
                list[wi] = list[--size]
                watchSizes[falseLit] = size
                if (falseLit == watchCleanupLit) watchCleanupIndex = 0
                state.work += localWork
                localWork = 0L
                addWatch(newLit, learnedIndex, otherLit, binary = false)
                continue
            }
            state.work += localWork + 1L
            localWork = 0L
            watchSizes[falseLit] = size
            if (otherTruth == LIT_FALSE) {
                recordConflict(learnedIndex)
                return false
            }
            if (!pinUnitClause(learnedIndex, otherLit, lIdx, otherIdx, falseLitLevel, curLevel, secondIsMax = false)) {
                return false
            }
            wi++
        }
        watchSizes[falseLit] = size
        state.work += localWork
        if (hasRetired && startIndex == 0) clearWatchRetired(falseLit)
        if (falseLit == watchCleanupLit) watchCleanupIndex = 0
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
        val effective = maxOf(minOf(falseLitLevel, curLevel), state.bindingTop)
        val antecedents = if (unitVar < state.problem.numBoolVars || effective <= state.bindingTop) {
            null
        } else intArrayOf(falseLit)
        return pinUnitRaw(learnedIndex, unitLit, antecedents, falseLitLevel, curLevel)
    }

    private fun pinUnitClause(
        learnedIndex: Int,
        unitLit: Int,
        lIdx: Int,
        otherIdx: Int,
        falseLitLevel: Int,
        curLevel: Int,
        secondIsMax: Boolean,
    ): Boolean {
        val page = payloads.pageFor(learnedIndex)
        val pSlot = learnedIndex and NativeLearnedPayloads.PAGE_MASK
        val slab = page.slab
        val start = page.offsets[pSlot]
        val len = page.lengths[pSlot]
        val maxFalseLevel = if (secondIsMax || falseLitLevel >= curLevel) {
            minOf(falseLitLevel, curLevel)
        } else {
            var max = falseLitLevel
            for (k in 0 until len) {
                if (k == lIdx || k == otherIdx) continue
                val lvl = litLevel(slab[start + k])
                if (lvl > max) {
                    max = lvl
                    if (max >= curLevel) {
                        max = curLevel
                        break
                    }
                }
            }
            max
        }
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
        val effectiveLevel = maxOf(maxFalseLevel, state.bindingTop)
        if (effectiveLevel <= state.bindingTop || len <= 1) return null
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
        state.currentLevel = effectiveLevel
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

    private fun highestLevelLiteral(slab: IntArray, start: Int, len: Int, excluded: Int): Int {
        var best = -1
        var bestLevel = -1
        for (k in 0 until len) {
            if (k == excluded) continue
            val lvl = litLevel(slab[start + k])
            if (best < 0 || lvl > bestLevel) {
                best = k
                bestLevel = lvl
            }
        }
        return best
    }

    private fun litWork(lit: Int): Long = if ((lit ushr 1) < state.problem.numBoolVars) 1L else 2L

    private fun litLevel(lit: Int): Int {
        val v = lit ushr 1
        val numBools = state.problem.numBoolVars
        return if (v < numBools) {
            state.booleanReasons.levelAt(v)
        } else {
            state.atomLevelForConflict(v - numBools)
        }
    }

    // Unboxed literal truth: LIT_UNDEF (0), LIT_TRUE (1), or LIT_FALSE (2).
    private fun evalLit(lit: Int): Int {
        val v = lit ushr 1
        val neg = lit and 1
        val numBools = state.problem.numBoolVars
        if (v < numBools) {
            val assignments = state.assignments
            return if (!assignments.assignedAt(v)) {
                LIT_UNDEF
            } else if (assignments.valueAt(v) == (neg == 0)) LIT_TRUE else LIT_FALSE
        }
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
        val store = state.learned.store
        for (i in pendingAttachHead until pendingAttach.size) {
            visit()
            val idx = pendingAttach[i]
            if (idx in 0 until count && !state.learned.retiredOf(idx) &&
                store[idx, GeneralLearnedRows.STAGES] and 2 == 0
            ) reference(idx)
        }
        for (i in recheckHead until rechecks.size) {
            visit()
            val idx = rechecks[i]
            if (idx in 0 until count && !state.learned.retiredOf(idx)) reference(idx)
        }
    }

    fun sweepRetired(budget: ReclamationPreparation) {
        payloads.sweepDirectory(budget)
        if (retiredCount == 0) return
        if (watchCleanupEpoch < 0) {
            if (watchCleanupEpoch.inv() == retiredCount) return
            budget.fund(4L)
            watchCleanupEpoch = retiredCount
        }
        val learned = state.learned
        while (watchCleanupLit < watchLists.size) {
            budget.fund(4L)
            val lit = watchCleanupLit
            val holdsRetired = watchRetiredBit(lit)
            if (watchCleanupIndex == 0) watchCleanupListEpoch = retiredCount
            val list = watchLists[lit]
            val size = watchSizes[lit]
            if (!holdsRetired || list == null || watchCleanupIndex >= size) {
                if (list != null && size == 0) {
                    watchLists[lit] = null
                } else if (list != null && size > 0 &&
                    list.size > FLAT_WATCH_INITIAL_CAPACITY &&
                    size * FLAT_WATCH_TRIM_DIVISOR < list.size
                ) {
                    val target = maxOf(size, FLAT_WATCH_INITIAL_CAPACITY)
                    val trimWork = 5L + target * 2L
                    val trimScratch = target.toLong() * Long.SIZE_BYTES
                    if (budget.supports(trimWork, trimScratch)) {
                        budget.fund(trimWork, trimScratch)
                        watchLists[lit] = list.copyOf(target)
                    }
                }
                if (holdsRetired && watchCleanupListEpoch == retiredCount) clearWatchRetired(lit)
                watchCleanupLit++
                watchCleanupIndex = 0
            } else {
                val learnedIndex = list[watchCleanupIndex].toInt() and Int.MAX_VALUE
                if (learned.retiredBit(learnedIndex)) {
                    budget.fund(4L)
                    val last = size - 1
                    list[watchCleanupIndex] = list[last]
                    watchSizes[lit] = last
                } else {
                    watchCleanupIndex++
                }
            }
            budget.advanced()
        }
        budget.fund(4L)
        watchCleanupEpoch = watchCleanupEpoch.inv()
        watchCleanupLit = 0
        watchCleanupIndex = 0
    }

    fun prepareRemap(budget: ReclamationPreparation, retained: BooleanArray) {
        payloads.prepareRemap(budget)
        payloads.prepareRetainedRemap(budget, retained)
        budget.atomic(watchLists.size.toLong() * 2L + watch0.size.toLong() * 2L + 8L)
        for (lit in watchLists.indices) {
            budget.visit()
            val list = watchLists[lit] ?: continue
            val size = watchSizes[lit]
            budget.atomic(size.toLong() + 2L, size.toLong() * Long.SIZE_BYTES)
        }
        for (column in listOf(learnedUnits, pendingAttach, rechecks, atomReasonPinPos, atomReasonIndex)) {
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
        val n = remap.size
        val retiredSurvivors = state.learned.retiredCount > 0
        for (i in 0 until n) {
            state.work++
            if (remap[i] < 0) payloads.release(i)
        }
        for (i in 0 until n) {
            val target = remap[i]
            if (target >= 0) {
                if (i < watch0.size && target < watch0.size) {
                    watch0[target] = watch0[i]
                    watch1[target] = watch1[i]
                }
                state.work += payloads.move(i, target)
            }
        }
        if (watch0.size > LEARNED_POLICY_INITIAL_ROWS && newCount * FLAT_WATCH_TRIM_DIVISOR < watch0.size) {
            val targetCap = maxOf(newCount, LEARNED_POLICY_INITIAL_ROWS)
            watch0 = watch0.copyOf(targetCap)
            watch1 = watch1.copyOf(targetCap)
            state.work += targetCap * 2L
        }
        state.work += payloads.trimTo(newCount)

        for (lit in watchLists.indices) {
            state.work++
            val list = watchLists[lit] ?: continue
            val size = watchSizes[lit]
            var w = 0
            for (r in 0 until size) {
                state.work++
                val entry = list[r]
                val raw = entry.toInt()
                val oldIdx = raw and Int.MAX_VALUE
                val nextIdx = if (oldIdx in remap.indices) remap[oldIdx] else -1
                if (nextIdx < 0) continue
                list[w++] = packWatch(nextIdx, (entry ushr 32).toInt(), binary = raw < 0)
            }
            watchSizes[lit] = w
            if (w == 0) {
                watchLists[lit] = null
                clearWatchRetired(lit)
            } else {
                if (list.size > FLAT_WATCH_INITIAL_CAPACITY && w * FLAT_WATCH_TRIM_DIVISOR < list.size) {
                    val target = maxOf(w, FLAT_WATCH_INITIAL_CAPACITY)
                    watchLists[lit] = list.copyOf(target)
                    state.work += target * 2L
                }
                if (retiredSurvivors) markWatchRetired(lit) else clearWatchRetired(lit)
            }
        }

        watchCleanupLit = 0
        watchCleanupIndex = 0
        watchCleanupEpoch = -1
        watchCleanupListEpoch = 0

        var pending = 0
        for (i in pendingAttachHead until pendingAttach.size) {
            state.work++
            val next = remap[pendingAttach[i]]
            if (next >= 0 && !state.learned.retiredOf(next)) pendingAttach[pending++] = next
        }
        pendingAttach.truncateTo(pending)
        pendingAttachHead = 0

        var queued = 0
        for (i in recheckHead until rechecks.size) {
            state.work++
            val next = remap[rechecks[i]]
            if (next >= 0 && !state.learned.retiredOf(next)) rechecks[queued++] = next
        }
        rechecks.truncateTo(queued)
        recheckHead = 0

        learnedUnits.clear()
        mismatchedLevelPins = 0
        retiredCount = 0
        for (i in 0 until newCount) {
            state.work++
            if (state.learned.store[i] !== FlatLearnedClausePropagator) continue
            if (state.learned.retiredOf(i)) {
                retiredCount++
                continue
            }
            if (literalCountOf(i) <= 1) learnedUnits.add(i)
            if (state.learned.store[i, GeneralLearnedRows.STAGES] and MISMATCHED_LEVEL_PIN_STAGE != 0) {
                mismatchedLevelPins++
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

        for (column in listOf(learnedUnits, pendingAttach, rechecks, atomReasonPinPos, atomReasonIndex)) {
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
        // Two-pass bit-inversion handles aliased marker arrays (shared across `atoms.ant`, `intMinAntecedents`,
        // `undo`, and `boundHistory`) so each array is remapped strictly once without allocating a visited set.
        forEachLiveAtomReason { stageRemapFlatClauseMarker(it, remap) }
        forEachLiveAtomReason { finishRemapFlatClauseMarker(it) }
        state.lazyReasonMemo.clear()
    }

    // Internal test/inspection helpers.
    internal fun watchPostingSize(lit: Int): Int = if (lit in 0 until watchSizes.size) watchSizes[lit] else 0
    internal fun watchBackingCapacity(lit: Int): Int =
        if (lit in 0 until watchLists.size) watchLists[lit]?.size ?: 0 else 0

    internal companion object {
        private const val LIT_UNDEF = 0
        private const val LIT_TRUE = 1
        private const val LIT_FALSE = 2

        private const val BINARY_FLAG = 0x80000000L

        private const val PENDING_ATTACH_STAGE = 4
        private const val PURE_BOOL_STAGE = 16
        internal const val MISMATCHED_LEVEL_PIN_STAGE = 64
        internal const val RECHECK_QUEUED_STAGE = 128
    }
}
