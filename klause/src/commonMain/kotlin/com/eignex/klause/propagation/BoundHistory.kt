package com.eignex.klause.propagation

import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.overlapsRange
import com.eignex.klause.util.SharingMemoryObservation
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.LongArrayList
import com.eignex.util.collections.MutableLongIntMap
import com.eignex.util.collections.storage.borrowBackingArray
import com.eignex.util.collections.storage.primitiveCapacityBytes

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

    private var survivorRestrictionHistory: MutableMap<Int, RevRef<SurvivorRestrictionHistory?>>? = null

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
        var lo = 0
        var hi = moves.size
        while (lo < hi) {
            val mid = (lo + hi) ushr 1
            if (moves[mid] >= atTrail) hi = mid else lo = mid + 1
        }
        return if (lo < moves.size) lo else -1
    }

    // The number of `v`'s logged bound moves that came before its lower (`lower`) or upper bound reached `k`. The
    // bound only tightens along the path, so the records whose prior bound already reached k form a suffix; the one
    // just before it is the move that reached k, and its post-move state is the next record's prior state, or the
    // live one.
    inline fun movesBefore(v: Int, k: Long, lower: Boolean, visit: () -> Unit = {}): Int {
        val priors = (if (lower) boundMovePriorMin[v] else boundMovePriorMax[v]) ?: return 0
        var lo = 0
        var hi = priors.size
        while (lo < hi) {
            visit()
            val mid = (lo + hi) ushr 1
            val prior = priors[mid]
            if (if (lower) prior >= k else prior <= k) hi = mid else lo = mid + 1
        }
        return lo
    }

    fun endpointTrail(v: Int, lower: Boolean, live: Long, budget: ArithmeticLearningBudget): Int? {
        val count = movesBefore(v, live, lower) { budget.spend() }
        return if (count == 0) null else movePosition(v, count - 1)
    }

    fun holeCount(v: Int): Int = holeHistVal[v]?.size ?: 0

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
        val histories = survivorRestrictionHistory ?: HashMap<Int, RevRef<SurvivorRestrictionHistory?>>()
            .also { survivorRestrictionHistory = it }
        val cell = histories.getOrPut(v) { RevRef(state, null) }
        // A conditional premise establishes the full allowed set. The intersection also needs prior exclusions.
        val level = state.currentLevel
        val allowed = if (level > 0 && reason != null) survivors else null
        cell.set(SurvivorRestrictionHistory(before, after, level, state.undo.size, reason, allowed, cell.value))
    }

    fun latestSurvivorRestriction(v: Int): SurvivorRestrictionHistory? =
        survivorRestrictionHistory?.get(v)?.value

    private fun survivorRestrictionFor(v: Int, value: Long): SurvivorRestrictionHistory? {
        var history = latestSurvivorRestriction(v)
        while (history != null) {
            if (value in history.before && value !in history.after) return history
            history = history.previous
        }
        return null
    }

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

    fun observeReasons(sample: SharingMemoryObservation, add: (IntArray?) -> Unit) {
        sample.ownedReferences(holeHistAnt, holeHistAnt.size.toLong(), true)
        holeHistAnt.forEach {
            sample.step()
            if (it != null) {
                sample.ownedReferences(it, it.size.toLong(), true)
                it.forEach(add)
            }
        }
    }

    fun indexMemory(sample: SharingMemoryObservation): Long {
        var historyBytes = 0L
        for (columns in listOf(boundMoves, holeHistLvl, holeHistPos)) {
            for (column in columns) {
                sample.step()
                historyBytes += (column?.borrowBackingArray()?.size?.toLong() ?: 0L) * Int.SIZE_BYTES
                if (column != null)
                    sample.owned(
                        column.borrowBackingArray(),
                        column.borrowBackingArray().size.toLong() * Int.SIZE_BYTES,
                        true,
                    )
            }
        }
        for (columns in listOf(boundMovePriorMin, boundMovePriorMax, holeHistVal)) {
            for (column in columns) {
                sample.step()
                historyBytes += column?.primitiveCapacityBytes ?: 0L
                if (column != null) sample.owned(column, column.primitiveCapacityBytes, true)
            }
        }
        for (index in holeHistIndex) {
            sample.step()
            historyBytes += index?.primitiveCapacityBytes ?: 0L
            if (index != null) sample.owned(index, index.primitiveCapacityBytes, true)
        }
        return historyBytes
    }

    fun observeReferences(sample: SharingMemoryObservation): Long {
        for (refs in listOf(boundMoves, holeHistLvl, holeHistPos)) {
            sample.ownedReferences(refs, refs.size.toLong(), true)
        }
        for (refs in listOf(boundMovePriorMin, boundMovePriorMax, holeHistVal)) {
            sample.ownedReferences(refs, refs.size.toLong(), true)
        }
        sample.ownedReferences(holeHistIndex, holeHistIndex.size.toLong(), true)
        return boundMoves.size.toLong() + holeHistLvl.size + holeHistPos.size +
            boundMovePriorMin.size + boundMovePriorMax.size + holeHistVal.size + holeHistIndex.size
    }

    companion object {
        fun preparation(size: Int): Sequence<BoundHistory?> = sequence {
            val holeHistAnt = arrayOfNulls<ArrayList<IntArray?>>(size)
            yield(null)
            val boundMoves = arrayOfNulls<IntArrayList>(size)
            yield(null)
            val boundMovePriorMin = arrayOfNulls<LongArrayList>(size)
            yield(null)
            val boundMovePriorMax = arrayOfNulls<LongArrayList>(size)
            yield(null)
            val holeHistVal = arrayOfNulls<LongArrayList>(size)
            yield(null)
            val holeHistIndex = arrayOfNulls<MutableLongIntMap>(size)
            yield(null)
            val holeHistLvl = arrayOfNulls<IntArrayList>(size)
            yield(null)
            val holeHistPos = arrayOfNulls<IntArrayList>(size)
            yield(null)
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
)

internal class RootHoleHistory {
    private val runs = LongArrayList()

    operator fun contains(value: Long): Boolean {
        val before = insertionPoint(value) - 1
        return before >= 0 && value <= runs[before * 2 + 1]
    }

    fun add(value: Long) {
        val index = insertionPoint(value) * 2
        val before = index - 2
        if (before >= 0 && value <= runs[before + 1]) return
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

    private fun insertionPoint(value: Long): Int {
        var low = 0
        var high = runs.size / 2
        while (low < high) {
            val middle = (low + high) ushr 1
            if (runs[middle * 2] <= value) low = middle + 1 else high = middle
        }
        return low
    }
}
