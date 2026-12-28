package com.eignex.klause.solver.search

import com.eignex.klause.stats.GLUE_LBD
import com.eignex.klause.stats.OpenTheoryClauseStats
import com.eignex.klause.util.WorkMeter
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet
import com.eignex.util.collections.MutableIntIntMap
import kotlin.time.TimeSource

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

    // Primitive FIFO queues for clauses awaiting attachment or watch recheck.
    private val pendingAttach = IntArrayList()
    private var pendingAttachHead = 0
    private val pendingRecheck = IntArrayList()
    private var pendingRecheckHead = 0

    // Level-indexed deferred watch rechecks triggered on backtracking below a clause's watch level.
    private val deferredRechecks = DeferredWatchRecheckQueue()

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

    fun onRestart(cancelled: () -> Boolean = { false }, charge: () -> Unit = {}) {
        val budget = SharedReclamationBudget(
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
        } catch (_: SharedReclamationBudget.Stopped) {
            // Partial reduction or reclamation keeps its cursor; subsequent restarts resume cleanly.
        } finally {
            restarts++
            reductionNanos += started.elapsedNow().inWholeNanoseconds
        }
    }

    private fun sweepExternalQueues() {
        sweepQueue(pendingAttach, pendingAttachHead)
        pendingAttachHead = 0
        sweepQueue(pendingRecheck, pendingRecheckHead)
        pendingRecheckHead = 0
        deferredRechecks.sweep { store.isRetired(it) }
    }

    private fun sweepQueue(queue: IntArrayList, head: Int) {
        var write = 0
        for (i in head until queue.size) {
            val id = queue[i]
            if (!store.isRetired(id)) queue[write++] = id
        }
        queue.truncateTo(write)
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
        bindingScopedClauses.clear()
        inBindingScope = false
        propagatedTrail = 0
        unitsPending = false
    }

    private fun clearQueues() {
        pendingAttach.clear()
        pendingAttachHead = 0
        pendingRecheck.clear()
        pendingRecheckHead = 0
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
            val unbounded = SharedReclamationBudget(Long.MAX_VALUE, Long.MAX_VALUE, { false }, {})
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
        pendingAttach.add(id)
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

    private fun assertClause(id: Int, host: ClauseWatchHost): ComponentResult {
        if (store.markAsserted(id)) {
            chargeOrdinary(4L)
            lifecycle.note(LearnedKind.Clause, LearnedStage.Asserted)
        }
        return store.recheck(id, host, preserveReason)
    }

    private fun deferRecheck(id: Int, host: ClauseWatchHost) {
        val level = store.watchRecheckLevel(id, host)
        if (level <= 0) return
        deferredRechecks.add(level, id)
    }

    private fun computeClauseLbd(literals: IntArray, host: ClauseWatchHost): Int {
        chargeOrdinary(literals.size.toLong())
        return when (literals.size) {
            1 -> 1
            2 -> if (host.levelOf(literals[0]) == host.levelOf(literals[1])) 1 else 2
            3 -> {
                val l0 = host.levelOf(literals[0])
                val l1 = host.levelOf(literals[1])
                val l2 = host.levelOf(literals[2])
                var distinct = 1
                if (l1 != l0) distinct++
                if (l2 != l0 && l2 != l1) distinct++
                distinct
            }
            else -> {
                val levels = IntHashSet(literals.size)
                for (literal in literals) levels.add(host.levelOf(literal))
                levels.size
            }
        }
    }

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
        cancelled: () -> Boolean = { false },
    ): ComponentResult {
        val meter = activeMeter()
        val attached = drainPendingAttach(host, meter, cancelled)
        if (attached !is ComponentResult.Consistent) return attached
        val rechecked = drainPendingRecheck(host, meter, cancelled)
        if (rechecked !is ComponentResult.Consistent) return rechecked
        if (unitsPending) {
            unitsPending = false
            val result = store.propagateUnits(host)
            if (result !is ComponentResult.Consistent) {
                unitsPending = true
                return result
            }
        }
        val boolTrail = trail.boolTrail
        while (propagatedTrail < boolTrail.size) {
            val result = store.propagate(boolTrail[propagatedTrail++] xor 1, host, trail)
            if (result !is ComponentResult.Consistent) {
                propagatedTrail--
                return result
            }
        }
        return ComponentResult.Consistent
    }

    private fun drainPendingAttach(
        host: ClauseWatchHost,
        meter: WorkMeter?,
        cancelled: () -> Boolean,
    ): ComponentResult {
        var steps = 0
        while (pendingAttachHead < pendingAttach.size) {
            if ((steps++ and SEARCH_SCAN_POLL_MASK) == 0 && cancelled()) return ComponentResult.Indeterminate
            val id = pendingAttach[pendingAttachHead]
            if (store.isRetired(id) || !store.isPendingAttach(id)) {
                meter?.charge(1L)
                pendingAttachHead++
                continue
            }
            val result = assertClause(id, host)
            if (result is ComponentResult.Indeterminate) return result
            deferRecheck(id, host)
            store.clearPendingAttach(id)
            pendingAttachHead++
            if (result !is ComponentResult.Consistent) return result
        }
        if (pendingAttachHead > 0) {
            pendingAttach.clear()
            pendingAttachHead = 0
        }
        return ComponentResult.Consistent
    }

    private fun drainPendingRecheck(
        host: ClauseWatchHost,
        meter: WorkMeter?,
        cancelled: () -> Boolean,
    ): ComponentResult {
        var steps = 0
        while (pendingRecheckHead < pendingRecheck.size) {
            if ((steps++ and SEARCH_SCAN_POLL_MASK) == 0 && cancelled()) return ComponentResult.Indeterminate
            val id = pendingRecheck[pendingRecheckHead]
            if (store.isRetired(id) || !store.isPendingRecheck(id)) {
                meter?.charge(1L)
                pendingRecheckHead++
                continue
            }
            val result = store.recheck(id, host, preserveReason)
            if (result is ComponentResult.Indeterminate) return result
            deferRecheck(id, host)
            store.clearPendingRecheck(id)
            pendingRecheckHead++
            if (result !is ComponentResult.Consistent) return result
        }
        if (pendingRecheckHead > 0) {
            pendingRecheck.clear()
            pendingRecheckHead = 0
        }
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
        pendingRecheck.add(id)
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

// Level-indexed FIFO buckets paired with a max-heap of non-empty trigger levels so shallow backtracks skip untouched
// lower levels in O(1). [levelOfClause] records each clause's highest active trigger level (0 when absent) to suppress
// duplicate entries and filter superseded ones.
private class DeferredWatchRecheckQueue {
    val byLevel = ArrayList<IntArrayList?>()
    val activeLevels = IntArrayList()
    val dueLevels = IntArrayList()
    var levelOfClause = IntArray(0)

    fun hasDueAbove(decisionLevel: Int): Boolean =
        activeLevels.size > 0 && activeLevels[0] > decisionLevel

    fun add(level: Int, clauseId: Int) {
        ensureClauseCapacity(clauseId + 1)
        if (levelOfClause[clauseId] >= level) return
        levelOfClause[clauseId] = level
        while (byLevel.size <= level) byLevel.add(null)
        val bucket = byLevel[level] ?: IntArrayList().also { byLevel[level] = it }
        if (bucket.size == 0) pushLevel(level)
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
            val count = bucket.size
            if (count == 0) continue
            visited += count.toLong()
            for (i in 0 until count) {
                val id = bucket[i]
                if (levelOfClause[id] == level) {
                    levelOfClause[id] = 0
                    onDue(id)
                }
            }
            bucket.clear()
        }
        dueLevels.clear()
        return visited
    }

    inline fun sweep(isRetired: (Int) -> Boolean) {
        var writeLevels = 0
        for (idx in 0 until activeLevels.size) {
            val level = activeLevels[idx]
            val bucket = byLevel[level] ?: continue
            var write = 0
            for (i in 0 until bucket.size) {
                val id = bucket[i]
                if (isRetired(id)) {
                    levelOfClause[id] = 0
                    continue
                }
                if (levelOfClause[id] == level) bucket[write++] = id
            }
            bucket.truncateTo(write)
            if (write > 0) activeLevels[writeLevels++] = level
        }
        activeLevels.truncateTo(writeLevels)
        rebuildHeap()
    }

    fun clear() {
        for (idx in 0 until activeLevels.size) {
            val level = activeLevels[idx]
            val bucket = byLevel[level] ?: continue
            for (i in 0 until bucket.size) levelOfClause[bucket[i]] = 0
            bucket.clear()
        }
        activeLevels.clear()
        dueLevels.clear()
    }

    fun release() {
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
        var child = activeLevels.size
        activeLevels.add(level)
        while (child > 0) {
            val parent = (child - 1) ushr 1
            val parentLevel = activeLevels[parent]
            if (parentLevel >= level) break
            activeLevels[child] = parentLevel
            child = parent
        }
        activeLevels[child] = level
    }

    fun popMaxLevel(): Int {
        val max = activeLevels[0]
        val lastIndex = activeLevels.size - 1
        val moved = activeLevels[lastIndex]
        activeLevels.truncateTo(lastIndex)
        if (lastIndex > 0) siftDown(0, moved)
        return max
    }

    fun rebuildHeap() {
        for (start in (activeLevels.size ushr 1) - 1 downTo 0) {
            siftDown(start, activeLevels[start])
        }
    }

    private fun siftDown(start: Int, value: Int) {
        val size = activeLevels.size
        val half = size ushr 1
        var index = start
        while (index < half) {
            var child = (index shl 1) + 1
            var childValue = activeLevels[child]
            val right = child + 1
            if (right < size && activeLevels[right] > childValue) {
                child = right
                childValue = activeLevels[right]
            }
            if (value >= childValue) break
            activeLevels[index] = childValue
            index = child
        }
        activeLevels[index] = value
    }
}
