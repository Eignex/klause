package com.eignex.klause.propagation

import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.overlapsRange
import com.eignex.klause.util.partitionPoint
import com.eignex.klause.util.paused
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet
import com.eignex.util.collections.LongArrayList
import com.eignex.util.collections.MutableIntObjectMap
import com.eignex.util.collections.MutableLongIntMap

internal class BoundHistory private constructor(
    private val holeHistAnt: Array<ArrayList<IntArray?>?>,
    private val boundMoves: Array<IntArrayList?>,
    private val boundMovePriorMin: Array<LongArrayList?>,
    private val boundMovePriorMax: Array<LongArrayList?>,
    private val holeHistVal: Array<LongArrayList?>,
    private val holeHistIndex: Array<MutableLongIntMap?>,
    private val holeHistLvl: Array<IntArrayList?>,
    private val holeHistPos: Array<IntArrayList?>,
    private val rootHoleHist: Array<RootHoleHistory?>,
) {
    constructor(size: Int) : this(
        arrayOfNulls(size), arrayOfNulls(size), arrayOfNulls(size),
        arrayOfNulls(size), arrayOfNulls(size), arrayOfNulls(size),
        arrayOfNulls(size), arrayOfNulls(size), arrayOfNulls(size),
    )

    private var narrowingFactorList: Array<IntArrayList?>? = null
    private var narrowingFactorSet: Array<IntHashSet?>? = null
    private var narrowingUndoPos: IntArrayList? = null
    private var narrowingUndoVar: IntArrayList? = null

    private var survivorRestrictionHistory: MutableIntObjectMap<RevRef<SurvivorRestrictionHistory?>>? = null

    // Prior bounds stay contiguous so a binary search need not dereference scattered domain snapshots.
    fun recordMove(v: Int, position: Int, prior: IntDomain) {
        (boundMoves[v] ?: IntArrayList(initialCapacity = 4).also { boundMoves[v] = it }).add(position)
        (boundMovePriorMin[v] ?: LongArrayList(initialCapacity = 4).also { boundMovePriorMin[v] = it }).add(prior.min)
        (boundMovePriorMax[v] ?: LongArrayList(initialCapacity = 4).also { boundMovePriorMax[v] = it }).add(prior.max)
    }

    fun popMove(v: Int) {
        boundMoves[v]?.let { it.truncateTo(it.size - 1) }
        boundMovePriorMin[v]?.let { it.truncateTo(it.size - 1) }
        boundMovePriorMax[v]?.let { it.truncateTo(it.size - 1) }
    }

    fun movePosition(v: Int, index: Int): Int {
        val moves = boundMoves[v] ?: return -1
        return if (index in 0 until moves.size) moves[index] else -1
    }

    fun priorBound(v: Int, lower: Boolean, index: Int): Long =
        requireNotNull(if (lower) boundMovePriorMin[v] else boundMovePriorMax[v])[index]

    fun firstMoveAtOrAfter(v: Int, atTrail: Int): Int {
        val moves = boundMoves[v] ?: return -1
        val first = partitionPoint(0, moves.size) { moves[it] < atTrail }
        return if (first < moves.size) first else -1
    }

    // The number of `v`'s logged bound moves that came before its lower (`lower`) or upper bound reached `k`. The
    // bound only tightens along the path, so the records whose prior bound already reached k form a suffix; the one
    // just before it is the move that reached k, and its post-move state is the next record's prior state, or the
    // live one.
    inline fun movesBefore(v: Int, k: Long, lower: Boolean, visit: () -> Unit = {}): Int {
        val priors = (if (lower) boundMovePriorMin[v] else boundMovePriorMax[v]) ?: return 0
        return partitionPoint(0, priors.size) { index ->
            visit()
            val prior = priors[index]
            if (lower) prior < k else prior > k
        }
    }

    fun endpointTrail(v: Int, lower: Boolean, live: Long, budget: ArithmeticLearningBudget): Int? {
        val count = movesBefore(v, live, lower) { budget.spend() }
        return if (count == 0) null else movePosition(v, count - 1)
    }

    fun holeCount(v: Int): Int = holeHistVal[v]?.size ?: 0

    fun holeValueAt(v: Int, index: Int): Long = requireNotNull(holeHistVal[v])[index]

    fun rootHoleCount(v: Int): Int = rootHoleHist[v]?.count ?: 0

    inline fun forEachHole(v: Int, action: (Long) -> Unit) {
        val holes = holeHistVal[v] ?: return
        for (i in 0 until holes.size) action(holes[i])
    }

    // Late equality atoms can predate their first trail slot and still need the original carve reason.
    fun holeReason(v: Int, k: Long): IntArray? {
        if (rootHoleHist[v]?.contains(k) == true) return null
        val slot = holeHistIndex[v]?.getOrDefault(k, -1) ?: -1
        return if (slot >= 0) requireNotNull(holeHistAnt[v])[slot] else survivorRestrictionFor(v, k)?.reason
    }

    // The record is truncated on every undo, so a hit means `k` is excluded on the current path with a recorded
    // level and reason. Conflict derivation prefers that over the same-var complementary-bound citation, which
    // cycles for a value far from the live bound.
    fun hasHole(v: Int, k: Long): Boolean {
        if (rootHoleHist[v]?.contains(k) == true) return true
        return (holeHistIndex[v]?.getOrDefault(k, -1) ?: -1) >= 0 || survivorRestrictionFor(v, k) != null
    }

    fun recordSurvivorRestriction(
        state: PropagationState,
        v: Int,
        before: IntDomain,
        after: IntDomain,
        survivors: LongArray,
        reason: IntArray?,
    ) {
        val histories = survivorRestrictionHistory ?: MutableIntObjectMap<RevRef<SurvivorRestrictionHistory?>>()
            .also { survivorRestrictionHistory = it }
        val cell = histories.getOrPut(v) { RevRef(state, null) }
        // A conditional premise establishes the full allowed set. The intersection also needs prior exclusions.
        val level = state.currentLevel
        val allowed = if (level > 0 && reason != null) survivors else null
        cell.set(SurvivorRestrictionHistory(before, after, level, state.undo.size, reason, allowed, cell.value))
    }

    fun latestSurvivorRestriction(v: Int): SurvivorRestrictionHistory? =
        survivorRestrictionHistory?.get(v)?.value

    private fun survivorRestrictionFor(v: Int, value: Long): SurvivorRestrictionHistory? =
        latestSurvivorRestriction(v)?.removalOf(value)

    fun recordHole(v: Int, value: Long, level: Int, ant: IntArray?, position: Int, undoLogging: Boolean) {
        if (!undoLogging && position == 0 && level == 0 && ant == null && !hasHole(v, value)) {
            (rootHoleHist[v] ?: RootHoleHistory().also { rootHoleHist[v] = it }).add(value)
            return
        }
        val vals = holeHistVal[v] ?: LongArrayList(initialCapacity = 4).also { holeHistVal[v] = it }
        val lvls = holeHistLvl[v] ?: IntArrayList(initialCapacity = 4).also { holeHistLvl[v] = it }
        val ants = holeHistAnt[v] ?: ArrayList<IntArray?>(4).also { holeHistAnt[v] = it }
        val poss = holeHistPos[v] ?: IntArrayList(initialCapacity = 4).also { holeHistPos[v] = it }
        val index = holeHistIndex[v] ?: MutableLongIntMap(initialCapacity = 4).also { holeHistIndex[v] = it }
        if (index.getOrDefault(value, -1) < 0) index.put(value, vals.size)
        vals.add(value)
        lvls.add(level)
        ants.add(ant)
        poss.add(position)
    }

    // Undo-log size at the carve; -1 when no carve of the value is on record, such as a value past a bound.
    fun carvedAt(v: Int, k: Long): Int {
        if (rootHoleHist[v]?.contains(k) == true) return 0
        val slot = holeHistIndex[v]?.getOrDefault(k, -1) ?: -1
        return if (slot >= 0) requireNotNull(holeHistPos[v])[slot] else survivorRestrictionFor(v, k)?.position ?: -1
    }

    fun hasHoleCarvedAfter(v: Int, lo: Long, hi: Long, atTrail: Int): Boolean {
        val vals = holeHistVal[v]
        val poss = holeHistPos[v]
        if (vals != null && poss != null) {
            for (i in 0 until vals.size) {
                if (poss[i] > atTrail && vals[i] in lo..hi) return true
            }
        }
        var history = latestSurvivorRestriction(v)
        while (history != null) {
            if (history.position > atTrail && history.before.overlapsRange(lo, hi)) return true
            history = history.previous
        }
        return false
    }

    inline fun forEachHoleCarvedAtMost(v: Int, lo: Long, hi: Long, atTrail: Int, action: (Long) -> Unit) {
        val vals = holeHistVal[v] ?: return
        val poss = holeHistPos[v] ?: return
        for (i in 0 until vals.size) {
            if (poss[i] <= atTrail) {
                val value = vals[i]
                if (value in lo..hi) action(value)
            }
        }
    }

    // 0 when no search-time carve is on record: the hole predates the search and is a root fact.
    fun holeLevel(v: Int, k: Long): Int {
        if (rootHoleHist[v]?.contains(k) == true) return 0
        val slot = holeHistIndex[v]?.getOrDefault(k, -1) ?: -1
        return if (slot >= 0) requireNotNull(holeHistLvl[v])[slot] else survivorRestrictionFor(v, k)?.level ?: 0
    }

    fun truncateHoles(v: Int, size: Int) {
        val values = holeHistVal[v] ?: return
        val index = holeHistIndex[v]
        for (slot in values.size - 1 downTo size) {
            val value = values[slot]
            // The index names the first witness when a value has more than one record.
            if (index != null && index.getOrDefault(value, -1) == slot) index.remove(value)
        }
        values.truncateTo(size)
        holeHistLvl[v]?.truncateTo(size)
        holeHistAnt[v]?.let { reasons -> while (reasons.size > size) reasons.removeAt(reasons.size - 1) }
        holeHistPos[v]?.truncateTo(size)
    }

    // Distinct base factors that narrowed `v` along the current path, in first-narrowing order.
    // Recording `(undoSize, v)` on a sparse trail unwinds newly-added entries on backtrack without
    // per-mutation undo-log storage when conflict-factor collection is off.
    fun recordNarrowingFactor(v: Int, fid: Int, undoSize: Int, undoLogging: Boolean) {
        if (fid < 0) return
        val sets = narrowingFactorSet
            ?: arrayOfNulls<IntHashSet>(holeHistVal.size).also { narrowingFactorSet = it }
        val seen = sets[v] ?: IntHashSet(4).also { sets[v] = it }
        if (!seen.add(fid)) return
        val lists = narrowingFactorList
            ?: arrayOfNulls<IntArrayList>(holeHistVal.size).also { narrowingFactorList = it }
        val list = lists[v] ?: IntArrayList(initialCapacity = 4).also { lists[v] = it }
        list.add(fid)
        if (undoLogging) {
            val pos = narrowingUndoPos ?: IntArrayList().also { narrowingUndoPos = it }
            val vars = narrowingUndoVar ?: IntArrayList().also { narrowingUndoVar = it }
            pos.add(undoSize)
            vars.add(v)
        }
    }

    fun narrowingFactorCount(v: Int): Int = narrowingFactorList?.get(v)?.size ?: 0

    fun unwindNarrowingFactors(undoSize: Int) {
        val pos = narrowingUndoPos ?: return
        var top = pos.size - 1
        if (top < 0 || pos[top] <= undoSize) return
        val vars = requireNotNull(narrowingUndoVar)
        val lists = requireNotNull(narrowingFactorList)
        val sets = requireNotNull(narrowingFactorSet)
        while (top >= 0 && pos[top] > undoSize) {
            val v = vars[top]
            val list = requireNotNull(lists[v])
            val last = list.size - 1
            val fid = list[last]
            list.truncateTo(last)
            sets[v]?.remove(fid)
            top--
        }
        val keep = top + 1
        pos.truncateTo(keep)
        vars.truncateTo(keep)
    }

    inline fun forEachNarrowingFactor(v: Int, action: (Int) -> Unit) {
        val list = narrowingFactorList?.get(v) ?: return
        for (i in 0 until list.size) action(list[i])
    }

    inline fun forEachHoleReason(action: (IntArray?) -> Unit) {
        for (reasons in holeHistAnt) {
            if (reasons == null) continue
            for (i in 0 until reasons.size) action(reasons[i])
        }
        survivorRestrictionHistory?.forEach { _, cell ->
            var node = cell.value
            while (node != null) {
                action(node.reason)
                node = node.previous
            }
        }
    }

    companion object {
        fun preparation(size: Int): Sequence<BoundHistory?> = sequence {
            val holeHistAnt = paused(arrayOfNulls<ArrayList<IntArray?>>(size))
            val boundMoves = paused(arrayOfNulls<IntArrayList>(size))
            val boundMovePriorMin = paused(arrayOfNulls<LongArrayList>(size))
            val boundMovePriorMax = paused(arrayOfNulls<LongArrayList>(size))
            val holeHistVal = paused(arrayOfNulls<LongArrayList>(size))
            val holeHistIndex = paused(arrayOfNulls<MutableLongIntMap>(size))
            val holeHistLvl = paused(arrayOfNulls<IntArrayList>(size))
            val holeHistPos = paused(arrayOfNulls<IntArrayList>(size))
            val rootHoleHist = arrayOfNulls<RootHoleHistory>(size)
            yield(BoundHistory(
                holeHistAnt, boundMoves, boundMovePriorMin, boundMovePriorMax, holeHistVal,
                holeHistIndex, holeHistLvl, holeHistPos, rootHoleHist,
            ))
        }
    }
}

internal fun PropagationState.holeReasonFor(v: Int, k: Long): IntArray? = boundHistory.holeReason(v, k)

internal fun PropagationState.holeHistHas(v: Int, k: Long): Boolean = boundHistory.hasHole(v, k)

internal fun PropagationState.holeLevelFor(v: Int, k: Long): Int = boundHistory.holeLevel(v, k)

internal fun PropagationState.carvedAt(v: Int, k: Long): Int = boundHistory.carvedAt(v, k)

internal fun PropagationState.pushHoleHist(v: Int, value: Long, level: Int, ant: IntArray?) {
    boundHistory.recordHole(v, value, level, ant, undo.size, undoLogging)
}

internal class SurvivorRestrictionHistory(
    val before: IntDomain,
    val after: IntDomain,
    val level: Int,
    val position: Int,
    val reason: IntArray?,
    val allowed: LongArray?,
    val previous: SurvivorRestrictionHistory?,
) {
    // A late equality atom asks for the same carve's position, level and reason. Keeping the hit on
    // the immutable history chain's head makes undo restore the matching lookup along with the head.
    private var lastValue = 0L
    private var lastRemoval: SurvivorRestrictionHistory? = null

    fun removalOf(value: Long): SurvivorRestrictionHistory? {
        if (value == lastValue && lastRemoval != null) return lastRemoval
        var entry: SurvivorRestrictionHistory? = this
        while (entry != null) {
            if (value in entry.before && value !in entry.after) {
                lastValue = value
                lastRemoval = entry
                return entry
            }
            entry = entry.previous
        }
        return null
    }
}

internal class RootHoleHistory {
    private val runs = LongArrayList()
    var count: Int = 0
        private set

    operator fun contains(value: Long): Boolean {
        val before = insertionPoint(value) - 1
        return before >= 0 && value <= runs[before * 2 + 1]
    }

    fun add(value: Long) {
        val index = insertionPoint(value) * 2
        val before = index - 2
        if (before >= 0 && value <= runs[before + 1]) return
        count++
        val joinsBefore = before >= 0 && runs[before + 1] != Long.MAX_VALUE && runs[before + 1] + 1L == value
        val joinsAfter = index < runs.size && value != Long.MAX_VALUE && value + 1L == runs[index]
        when {
            joinsBefore && joinsAfter -> {
                runs[before + 1] = runs[index + 1]
                for (position in index until runs.size - 2) runs[position] = runs[position + 2]
                runs.truncateTo(runs.size - 2)
            }
            joinsBefore -> runs[before + 1] = value
            joinsAfter -> runs[index] = value
            else -> {
                runs.insertAt(index, value)
                runs.insertAt(index + 1, value)
            }
        }
    }

    private fun insertionPoint(value: Long): Int = partitionPoint(0, runs.size / 2) { runs[it * 2] <= value }
}
