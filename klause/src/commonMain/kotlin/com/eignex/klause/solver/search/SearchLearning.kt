package com.eignex.klause.solver.search

import com.eignex.klause.stats.GLUE_LBD
import com.eignex.klause.stats.OpenTheoryClauseStats
import com.eignex.klause.util.WorkMeter
import com.eignex.klause.util.siftHeapDown
import com.eignex.klause.util.siftHeapUp
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.MutableIntIntMap
import kotlin.time.TimeSource

// During compaction the queue consists of a live prefix and an unread suffix. A concurrent
// drain skips the gap and can consume either part before the next maintenance window.
private class QueueSweep {
    var read = 0
    var write = 0

    fun reset() {
        read = 0
        write = 0
    }

    fun next(index: Int): Int = if (index >= write && index < read) read else index

    inline fun compact(ids: IntArrayList, head: Int, budget: ReclamationPreparation, keep: (Int) -> Boolean) {
        read = maxOf(read, head)
        write = maxOf(write, head)
        while (read < ids.size) {
            budget.fund(1L)
            val id = ids[read++]
            if (keep(id)) ids[write++] = id
        }
        ids.truncateTo(write)
        reset()
    }
}

// Clause ids awaiting attachment or a watch recheck, first in first out.
private class PendingClauses {
    val ids = IntArrayList()
    var head = 0
    val sweep = QueueSweep()

    fun clear() {
        ids.clear()
        head = 0
        sweep.reset()
    }
}

internal class SearchLearning(
    private val learnedDb: SearchLearnedDbParams,
    private val chargeWork: WorkMeter? = null,
    private val meterSource: (() -> WorkMeter?)? = null,
    private val preserveReason: ((Int) -> Unit)? = null,
) {
    val lifecycle = LearnedLifecycle()
    private var store = FlatLearnedClauseStore(learnedDb.glueLbd, chargeWork, meterSource)

    // Variable -> learned clauseId currently justifying that variable on the trail (-1 when absent).
    private var denseReasons = EMPTY_INT_ARRAY
    private var sparseReasons: MutableIntIntMap? = null
    private var activeReasonCount = 0

    private val pendingAttach = PendingClauses()
    private val pendingRecheck = PendingClauses()
    private var sweepingQueue = 0

    // Level-indexed deferred watch rechecks triggered on backtracking below a clause's watch level.
    private val deferredRechecks = DeferredWatchRecheckQueue()
    private val levelCounter = DistinctLevelCounter()

    // Clause ids learned under an active repair binding scope.
    private var inBindingScope = false
    private val bindingScopedClauses = IntArrayList()

    private var propagatedTrail = 0
    private var unitsPending = false
    private var learnedClauses = 0L
    private var relearnedClauses = 0L
    private var restarts = 0L
    private var reductions = 0L
    private var droppedClauses = 0L
    private var peakLearnedClauses = 0L
    var glueClauses = 0L
        private set
    private var assertingConflicts = 0L
    private var nonAssertingConflicts = 0L
    private var reductionNanos = 0L
    private var releasedWatchVisits = 0L

    private fun activeMeter(): WorkMeter? = chargeWork ?: meterSource?.invoke()

    private fun chargeOrdinary(work: Long) {
        activeMeter()?.charge(work)
    }

    val size: Int get() = store.size
    val hasReasons: Boolean get() = activeReasonCount > 0

    fun hasPendingWork(trail: SearchTrail): Boolean =
        pendingAttach.head < pendingAttach.ids.size ||
            pendingRecheck.head < pendingRecheck.ids.size ||
            unitsPending ||
            (store.size > 0 && propagatedTrail < trail.boolTrail.size)

    fun explanationOf(index: Int): SearchExplanation = store.explanationOf(index)

    fun chargeExplanation(index: Int) = store.chargeExplanation(index)

    // An active reason pins its clause against retirement until the assignment is retracted.
    fun copyReason(variable: Int): SearchExplanation? {
        val id = reasonClauseOf(variable)
        return if (id < 0) null else store.copyExplanation(id)
    }

    fun onConflict(asserting: Boolean) {
        if (asserting) assertingConflicts++ else nonAssertingConflicts++
    }

    fun onReasonUsed(variable: Int, host: ClauseWatchHost) {
        val clauseId = reasonClauseOf(variable)
        if (clauseId >= 0) store.noteUsedInConflict(clauseId, host)
    }

    fun onRestart(cancelled: () -> Boolean = { false }, charge: (Long) -> Unit = {}) {
        val budget = ReclamationPreparation(
            learnedDb.reclamationWork,
            learnedDb.reclamationScratchBytes,
            cancelled,
            charge,
        )
        val started = TimeSource.Monotonic.markNow()
        try {
            val cap = learnedDb.maxClauses
            if (cap != null) {
                store.reduceToCap(cap, budget, onReductionStarted = { reductions++ }) { retiredId ->
                    store.clearPendingRecheck(retiredId)
                    lifecycle.note(LearnedKind.Clause, LearnedStage.Retired)
                    droppedClauses++
                }
            }
            if (!inBindingScope && store.shouldReclaim()) {
                store.advanceReclamation(budget, ::sweepExternalQueues)
            }
        } catch (_: ReclamationPreparation.Deferred) {
            // Partial reduction or reclamation keeps its cursor; subsequent restarts resume cleanly.
        } finally {
            restarts++
            reductionNanos += started.elapsedNow().inWholeNanoseconds
        }
    }

    private fun sweepExternalQueues(budget: ReclamationPreparation) {
        if (sweepingQueue == 0) {
            pendingAttach.sweep.compact(pendingAttach.ids, pendingAttach.head, budget) { !store.isRetired(it) }
            sweepingQueue++
        }
        if (sweepingQueue == 1) {
            pendingRecheck.sweep.compact(pendingRecheck.ids, pendingRecheck.head, budget) { !store.isRetired(it) }
            sweepingQueue++
        }
        deferredRechecks.sweep(budget) { store.isRetired(it) }
        sweepingQueue = 0
    }

    fun onRetraction(trailSize: Int, decisionLevel: Int) {
        if (propagatedTrail > trailSize) propagatedTrail = trailSize
        unitsPending = store.unitCount > 0
        store.onRetraction(decisionLevel)
        val visited = deferredRechecks.drainAbove(decisionLevel) { queueRecheck(it) }
        if (visited > 0L) chargeOrdinary(visited)
    }

    fun snapshot(): OpenTheoryClauseStats = OpenTheoryClauseStats(
        learnedClauses, relearnedClauses, restarts, reductions, droppedClauses,
        size.toLong(), peakLearnedClauses, releasedWatchVisits + store.watchVisits,
        assertingConflicts, nonAssertingConflicts, reductionNanos, lifecycle.snapshot(),
    )

    internal fun release() {
        if (store.allocatedSlots > 0 || activeReasonCount > 0) {
            chargeOrdinary(96L)
            releasedWatchVisits += store.watchVisits
            store = FlatLearnedClauseStore(learnedDb.glueLbd, chargeWork, meterSource)
            denseReasons = EMPTY_INT_ARRAY
            sparseReasons = null
            activeReasonCount = 0
        }
        clearQueues()
        deferredRechecks.release()
        levelCounter.release()
        bindingScopedClauses.clear()
        inBindingScope = false
        propagatedTrail = 0
        unitsPending = false
    }

    private fun clearQueues() {
        sweepingQueue = 0
        pendingAttach.clear()
        pendingRecheck.clear()
        deferredRechecks.clear()
    }

    fun beginBindingScope() {
        check(!inBindingScope)
        inBindingScope = true
        bindingScopedClauses.clear()
    }

    // Retires every clause learned under the binding, units and clauses awaiting attachment included. The caller has
    // retracted every level at which one of them could be a reason.
    fun endBindingScope() {
        if (!inBindingScope) return
        inBindingScope = false
        for (i in 0 until bindingScopedClauses.size) {
            val id = bindingScopedClauses[i]
            if (!store.isRetired(id) && !store.isPermanent(id)) {
                store.clearPendingAttach(id)
                store.clearPendingRecheck(id)
                store.retireScoped(id)
                lifecycle.note(LearnedKind.Clause, LearnedStage.Retired)
            }
        }
        bindingScopedClauses.clear()
        store.sweepRetiredUnits()
        unitsPending = store.unitCount > 0
        if (store.size == 0) {
            store.clearAll()
            clearQueues()
        } else if (store.shouldReclaim()) {
            val unbounded = ReclamationPreparation(Long.MAX_VALUE, Long.MAX_VALUE, { false }, {})
            store.advanceReclamation(unbounded, ::sweepExternalQueues)
        }
    }

    internal val allocatedClauseSlots: Int get() = store.allocatedSlots
    internal val usedLiteralInts: Int get() = store.usedLiteralInts

    // Returns the clause's LBD when newly admitted, or -1 when empty or already present.
    fun learn(literals: IntArray, host: ClauseWatchHost): Int {
        lifecycle.note(LearnedKind.Clause, LearnedStage.Constructed)
        if (literals.isEmpty()) return -1
        val lbd = computeClauseLbd(literals, host)
        val encoded = store.addOrFind(literals, lbd)
        if (encoded == -1) return -1
        val id = store.decodeClauseId(encoded)
        if (store.isExistingResult(encoded)) {
            relearnedClauses++
            if (store.isAttached(id)) queueRecheck(id)
            return -1
        }
        if (inBindingScope) bindingScopedClauses.add(id)
        store.setPendingAttach(id)
        pendingAttach.ids.add(id)
        noteAdmitted(lbd)
        return lbd
    }

    private fun noteAdmitted(lbd: Int) {
        lifecycle.note(LearnedKind.Clause, LearnedStage.Admitted)
        learnedClauses++
        if (lbd <= GLUE_LBD) glueClauses++
        peakLearnedClauses = maxOf(peakLearnedClauses, size.toLong())
    }

    fun addLemma(literals: IntArray, host: ClauseWatchHost): ComponentResult {
        lifecycle.note(LearnedKind.Clause, LearnedStage.Constructed)
        if (literals.isEmpty()) return ComponentResult.Conflict(SearchExplanation(IntArray(0)))
        val lbd = computeClauseLbd(literals, host)
        val encoded = store.addPermanent(literals, lbd)
        if (encoded == -1) return ComponentResult.Conflict(SearchExplanation(IntArray(0)))
        val id = store.decodeClauseId(encoded)
        if (!store.isExistingResult(encoded)) {
            noteAdmitted(lbd)
        } else if (store.isPendingAttach(id)) {
            store.clearPendingAttach(id)
        }
        val result = assertClause(id, host)
        deferRecheck(id, host)
        return result
    }

    private fun assertClause(
        id: Int,
        host: ClauseWatchHost,
        cancelled: () -> Boolean = { false },
        trailSize: Int = -1,
    ): ComponentResult {
        if (store.markAsserted(id)) {
            chargeOrdinary(4L)
            lifecycle.note(LearnedKind.Clause, LearnedStage.Asserted)
        }
        return store.recheck(id, host, preserveReason, cancelled, trailSize)
    }

    private fun deferRecheck(id: Int, host: ClauseWatchHost) {
        val level = store.watchRecheckLevel(id, host)
        if (level <= 0) return
        deferredRechecks.add(level, id)
    }

    private fun computeClauseLbd(literals: IntArray, host: ClauseWatchHost): Int {
        chargeOrdinary(literals.size.toLong())
        return levelCounter.count(literals, host)
    }

    internal fun literalBlockDistance(literals: IntArray, lookup: LiteralLevelLookup): Int =
        levelCounter.count(literals, lookup)

    fun unassignedPermanentLiteral(
        host: ClauseWatchHost,
        cancelled: () -> Boolean = { false },
    ): Int = if (!store.hasPermanent) {
        FlatLearnedClauseStore.PERMANENT_SCAN_NONE
    } else {
        store.unassignedPermanentLiteral(host, cancelled)
    }

    fun propagate(
        host: ClauseWatchHost,
        trail: SearchTrail,
        boundedPolling: Boolean = false,
        cancelled: () -> Boolean = { false },
    ): ComponentResult {
        val meter = activeMeter()
        val boolTrail = trail.boolTrail
        val attached = pendingAttach.drain(
            host, meter, cancelled,
            pending = { store.isPendingAttach(it) },
            admit = { assertClause(it, host, cancelled, boolTrail.size) },
            settle = { store.clearPendingAttach(it) },
        )
        if (attached !is ComponentResult.Consistent) return attached
        val rechecked = pendingRecheck.drain(
            host, meter, cancelled,
            pending = { store.isPendingRecheck(it) },
            admit = { store.recheck(it, host, preserveReason, cancelled, boolTrail.size) },
            settle = { store.clearPendingRecheck(it) },
        )
        if (rechecked !is ComponentResult.Consistent) return rechecked
        if (unitsPending) {
            unitsPending = false
            val result = store.propagateUnits(host, cancelled)
            if (result !is ComponentResult.Consistent) {
                unitsPending = true
                return result
            }
        }
        // Without live clauses the whole suffix is inert. Polling on an unrelated component's
        // assignment could interrupt its decision before it commits, even on a one-step slice.
        if (store.size == 0 && propagatedTrail < boolTrail.size) {
            meter?.charge((boolTrail.size - propagatedTrail).toLong())
            propagatedTrail = boolTrail.size
        }
        val first = propagatedTrail
        val bounded = boundedPolling && meter == null
        while (propagatedTrail < boolTrail.size) {
            if (store.trailPollDue(bounded, propagatedTrail == first) && cancelled()) {
                return ComponentResult.Indeterminate
            }
            val result = store.propagate(boolTrail[propagatedTrail] xor 1, host, trail, cancelled)
            if (result !is ComponentResult.Consistent) return result
            propagatedTrail++
        }
        return ComponentResult.Consistent
    }

    private inline fun PendingClauses.drain(
        host: ClauseWatchHost,
        meter: WorkMeter?,
        cancelled: () -> Boolean,
        pending: (Int) -> Boolean,
        admit: (Int) -> ComponentResult,
        settle: (Int) -> Unit,
    ): ComponentResult {
        var steps = 0
        while (head < ids.size) {
            if ((steps++ and SEARCH_SCAN_POLL_MASK) == 0 && cancelled()) return ComponentResult.Indeterminate
            head = sweep.next(head)
            if (head == ids.size) break
            val id = ids[head]
            if (store.isRetired(id) || !pending(id)) {
                meter?.charge(1L)
                head++
                continue
            }
            val result = admit(id)
            if (result is ComponentResult.Indeterminate) return result
            deferRecheck(id, host)
            settle(id)
            head++
            if (result !is ComponentResult.Consistent) return result
        }
        if (head > 0) clear()
        return ComponentResult.Consistent
    }

    fun implied(index: Int, literal: Int) {
        val variable = literal ushr 1
        val previous = reasonClauseOf(variable)
        if (previous >= 0) {
            store.decrementReasonCount(previous)
            activeReasonCount--
        }
        store.incrementReasonCount(index)
        setReasonClause(variable, index)
        activeReasonCount++
        consumed(index)
    }

    fun unassigned(variable: Int) {
        val id = clearReasonClause(variable)
        if (id < 0) return
        activeReasonCount--
        store.decrementReasonCount(id)
        queueRecheck(id)
    }

    private fun queueRecheck(id: Int) {
        if (store.isPendingRecheck(id) || store.isRetired(id)) return
        store.setPendingRecheck(id)
        pendingRecheck.ids.add(id)
    }

    fun consumed(index: Int) {
        if (!store.markConsumed(index)) return
        chargeOrdinary(4L)
        lifecycle.note(LearnedKind.Clause, LearnedStage.Consumed)
    }

    private fun reasonClauseOf(variable: Int): Int {
        if (variable in denseReasons.indices) return denseReasons[variable]
        return sparseReasons?.getOrDefault(variable, -1) ?: -1
    }

    private fun setReasonClause(variable: Int, clauseId: Int) {
        if (variable in 0 until TRAIL_DENSE_BOOL_LIMIT) {
            if (variable >= denseReasons.size) {
                val old = denseReasons.size
                val grown = maxOf(variable + 1, old + (old ushr 1) + 16).coerceAtMost(TRAIL_DENSE_BOOL_LIMIT)
                denseReasons = denseReasons.copyOf(grown).also { it.fill(-1, old, grown) }
            }
            denseReasons[variable] = clauseId
            return
        }
        val sparse = sparseReasons ?: MutableIntIntMap().also { sparseReasons = it }
        sparse.put(variable, clauseId)
    }

    private fun clearReasonClause(variable: Int): Int {
        if (variable in denseReasons.indices) {
            val prev = denseReasons[variable]
            denseReasons[variable] = -1
            return prev
        }
        val sparse = sparseReasons ?: return -1
        val prev = sparse.getOrDefault(variable, -1)
        if (prev >= 0) sparse.remove(variable)
        return prev
    }

    private companion object {
        val EMPTY_INT_ARRAY = IntArray(0)
    }
}

// Counts distinct decision levels in a clause without per-clause allocation. Reads the level of each literal once
// and in order, except that a unit clause needs none. Clauses up to four literals stay in registers; wider clauses
// track levels 0..63 and the first out-of-range 64-level band in Long bitmasks before spilling remaining bands into
// a compact reusable IntArray scratchpad.
internal class DistinctLevelCounter {
    private var scratch = EMPTY_INT_ARRAY

    fun release() {
        scratch = EMPTY_INT_ARRAY
    }

    fun count(literals: IntArray, lookup: LiteralLevelLookup): Int = when (literals.size) {
        0 -> 0
        1 -> 1
        2 -> if (lookup.levelOf(literals[0]) == lookup.levelOf(literals[1])) 1 else 2
        3 -> countThree(lookup.levelOf(literals[0]), lookup.levelOf(literals[1]), lookup.levelOf(literals[2]))
        4 -> countFour(
            lookup.levelOf(literals[0]),
            lookup.levelOf(literals[1]),
            lookup.levelOf(literals[2]),
            lookup.levelOf(literals[3]),
        )
        else -> countWide(literals, lookup)
    }

    private fun countThree(l0: Int, l1: Int, l2: Int): Int {
        var distinct = 1
        if (l1 != l0) distinct++
        if (l2 != l0 && l2 != l1) distinct++
        return distinct
    }

    private fun countFour(l0: Int, l1: Int, l2: Int, l3: Int): Int {
        var distinct = 1
        if (l1 != l0) distinct++
        if (l2 != l0 && l2 != l1) distinct++
        if (l3 != l0 && l3 != l1 && l3 != l2) distinct++
        return distinct
    }

    private fun countWide(literals: IntArray, lookup: LiteralLevelLookup): Int {
        var lowMask = 0L
        var i = 0
        val n = literals.size
        while (i < n) {
            val level = lookup.levelOf(literals[i])
            if ((level and LEVEL_BAND_MASK) != 0) {
                return countDeep(literals, i, level, lowMask, lookup)
            }
            lowMask = lowMask or (1L shl level)
            i++
        }
        return lowMask.countOneBits()
    }

    private fun countDeep(
        literals: IntArray,
        firstDeepIndex: Int,
        firstDeepLevel: Int,
        initialLowMask: Long,
        lookup: LiteralLevelLookup,
    ): Int {
        var lowMask = initialLowMask
        val hiBase = firstDeepLevel and LEVEL_BAND_MASK
        var hiMask = 1L shl (firstDeepLevel and LEVEL_BIT_MASK)
        var i = firstDeepIndex + 1
        val n = literals.size
        while (i < n) {
            val level = lookup.levelOf(literals[i])
            val band = level and LEVEL_BAND_MASK
            if (band == 0) {
                lowMask = lowMask or (1L shl level)
            } else if (band == hiBase) {
                hiMask = hiMask or (1L shl (level and LEVEL_BIT_MASK))
            } else {
                return countMultiBand(literals, i, level, lowMask, hiBase, hiMask, lookup)
            }
            i++
        }
        return lowMask.countOneBits() + hiMask.countOneBits()
    }

    private fun countMultiBand(
        literals: IntArray,
        firstOtherIndex: Int,
        firstOtherLevel: Int,
        initialLowMask: Long,
        hiBase: Int,
        initialHiMask: Long,
        lookup: LiteralLevelLookup,
    ): Int {
        var lowMask = initialLowMask
        var hiMask = initialHiMask
        val buf = acquireLinearScratch()
        buf[0] = firstOtherLevel
        var otherCount = 1
        var lastOther = firstOtherLevel
        var i = firstOtherIndex + 1
        val n = literals.size
        while (i < n) {
            val level = lookup.levelOf(literals[i])
            val band = level and LEVEL_BAND_MASK
            if (band == 0) {
                lowMask = lowMask or (1L shl level)
            } else if (band == hiBase) {
                hiMask = hiMask or (1L shl (level and LEVEL_BIT_MASK))
            } else if (level != lastOther) {
                if (!containsLevel(buf, otherCount, level)) {
                    if (otherCount == LEARNED_LBD_LINEAR_SCAN_LIMIT) {
                        if (i + 1 == n) {
                            return lowMask.countOneBits() + hiMask.countOneBits() + otherCount + 1
                        }
                        return countSortedOverflow(
                            literals, i, level, lowMask, hiBase, hiMask, otherCount, lookup,
                        )
                    }
                    buf[otherCount++] = level
                }
                lastOther = level
            }
            i++
        }
        return lowMask.countOneBits() + hiMask.countOneBits() + otherCount
    }

    private fun countSortedOverflow(
        literals: IntArray,
        overflowIndex: Int,
        overflowLevel: Int,
        initialLowMask: Long,
        hiBase: Int,
        initialHiMask: Long,
        initialOtherCount: Int,
        lookup: LiteralLevelLookup,
    ): Int {
        val n = literals.size
        val buf = ensureScratch(initialOtherCount + (n - overflowIndex))
        var lowMask = initialLowMask
        var hiMask = initialHiMask
        var otherCount = initialOtherCount
        buf[otherCount++] = overflowLevel
        var lastOther = overflowLevel
        var i = overflowIndex + 1
        while (i < n) {
            val level = lookup.levelOf(literals[i])
            val band = level and LEVEL_BAND_MASK
            if (band == 0) {
                lowMask = lowMask or (1L shl level)
            } else if (band == hiBase) {
                hiMask = hiMask or (1L shl (level and LEVEL_BIT_MASK))
            } else if (level != lastOther) {
                buf[otherCount++] = level
                lastOther = level
            }
            i++
        }
        return lowMask.countOneBits() + hiMask.countOneBits() + sortAndCountDistinct(buf, otherCount)
    }

    private fun containsLevel(buf: IntArray, count: Int, level: Int): Boolean {
        for (k in 0 until count) {
            if (buf[k] == level) return true
        }
        return false
    }

    private fun sortAndCountDistinct(buf: IntArray, count: Int): Int {
        buf.sort(0, count)
        var distinct = 1
        var prev = buf[0]
        for (k in 1 until count) {
            val current = buf[k]
            if (current != prev) {
                distinct++
                prev = current
            }
        }
        return distinct
    }

    private fun acquireLinearScratch(): IntArray {
        if (scratch.size < LEARNED_LBD_LINEAR_SCAN_LIMIT) {
            scratch = IntArray(LEARNED_LBD_LINEAR_SCAN_LIMIT)
        }
        return scratch
    }

    private fun ensureScratch(required: Int): IntArray {
        if (scratch.size < required) {
            val doubled = if (scratch.size > Int.MAX_VALUE / 2) required else maxOf(required, scratch.size * 2)
            scratch = scratch.copyOf(doubled)
        }
        return scratch
    }

    private companion object {
        const val LEVEL_BAND_MASK = -64
        const val LEVEL_BIT_MASK = 63
        val EMPTY_INT_ARRAY = IntArray(0)
    }
}

// Level-indexed FIFO buckets paired with a max-heap of non-empty trigger levels so shallow backtracks skip untouched
// lower levels in O(1). [levelOfClause] records each clause's highest active trigger level (0 when absent) to suppress
// duplicate entries and filter superseded ones.
private class DeferredWatchRecheckQueue {
    val byLevel = ArrayList<IntArrayList?>()
    val activeLevels = IntArrayList()
    val dueLevels = IntArrayList()
    var levelOfClause = IntArray(0)
    val entries = QueueSweep()
    var sweepLevel = 0
    var levelPaid = false

    fun hasDueAbove(decisionLevel: Int): Boolean =
        activeLevels.size > 0 && activeLevels[0] > decisionLevel

    fun add(level: Int, clauseId: Int) {
        ensureClauseCapacity(clauseId + 1)
        if (levelOfClause[clauseId] >= level) return
        levelOfClause[clauseId] = level
        while (byLevel.size <= level) byLevel.add(null)
        val bucket = byLevel[level] ?: IntArrayList().also {
            byLevel[level] = it
            pushLevel(level)
        }
        bucket.add(clauseId)
    }

    inline fun drainAbove(decisionLevel: Int, onDue: (Int) -> Unit): Long {
        if (!hasDueAbove(decisionLevel)) return 0L
        dueLevels.clear()
        while (activeLevels.size > 0 && activeLevels[0] > decisionLevel) {
            dueLevels.add(popMaxLevel())
        }
        var visited = 0L
        // Drain popped levels in ascending order to match chronological insertion order across multi-level backjumps.
        for (levelIdx in dueLevels.size - 1 downTo 0) {
            val level = dueLevels[levelIdx]
            val bucket = byLevel[level] ?: continue
            byLevel[level] = null
            var i = 0
            while (i < bucket.size) {
                if (level == sweepLevel) i = entries.next(i)
                if (i == bucket.size) break
                visited++
                val id = bucket[i++]
                if (levelOfClause[id] == level) {
                    levelOfClause[id] = 0
                    onDue(id)
                }
            }
            if (level == sweepLevel) entries.reset()
        }
        dueLevels.clear()
        return visited
    }

    // Heap positions move on backtracks. Level indices are stable and an emptied level can
    // stay in the heap until it comes due, so no heap rebuild is needed.
    inline fun sweep(budget: ReclamationPreparation, isRetired: (Int) -> Boolean) {
        while (sweepLevel < byLevel.size) {
            if (!levelPaid) {
                budget.fund(1L)
                levelPaid = true
            }
            val bucket = byLevel[sweepLevel]
            if (bucket != null) {
                entries.compact(bucket, 0, budget) { id ->
                    if (isRetired(id)) levelOfClause[id] = 0
                    levelOfClause[id] == sweepLevel
                }
            }
            sweepLevel++
            levelPaid = false
        }
        sweepLevel = 0
    }

    fun clear() {
        entries.reset()
        sweepLevel = 0
        levelPaid = false
        for (idx in 0 until activeLevels.size) {
            val level = activeLevels[idx]
            val bucket = byLevel[level] ?: continue
            for (i in 0 until bucket.size) levelOfClause[bucket[i]] = 0
            byLevel[level] = null
        }
        activeLevels.clear()
        dueLevels.clear()
    }

    fun release() {
        entries.reset()
        sweepLevel = 0
        levelPaid = false
        byLevel.clear()
        activeLevels.clear()
        dueLevels.clear()
        levelOfClause = IntArray(0)
    }

    private fun ensureClauseCapacity(required: Int) {
        if (required <= levelOfClause.size) return
        val old = levelOfClause.size
        val grown = maxOf(required, old + (old ushr 1) + 16)
        levelOfClause = levelOfClause.copyOf(grown)
    }

    private fun pushLevel(level: Int) {
        activeLevels.add(level)
        siftHeapUp(activeLevels.size - 1, ::deeper, ::swap)
    }

    fun popMaxLevel(): Int {
        val max = activeLevels[0]
        val lastIndex = activeLevels.size - 1
        activeLevels[0] = activeLevels[lastIndex]
        activeLevels.truncateTo(lastIndex)
        siftDown(0)
        return max
    }

    private fun siftDown(start: Int) = siftHeapDown(start, activeLevels.size, ::deeper, ::swap)

    private fun deeper(a: Int, b: Int): Boolean = activeLevels[a] > activeLevels[b]

    private fun swap(a: Int, b: Int) {
        val level = activeLevels[a]
        activeLevels[a] = activeLevels[b]
        activeLevels[b] = level
    }
}
