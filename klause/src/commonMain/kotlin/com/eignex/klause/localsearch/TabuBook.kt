package com.eignex.klause.localsearch

import com.eignex.klause.ir.Problem
import com.eignex.util.collections.MutableIntIntMap
import com.eignex.util.collections.MutableIntLongMap

/**
 * Tabu and activity bookkeeping that [LocalSearchState]'s apply path advances: the accepted-move [step] clock, the
 * per-variable [lastTouched] stamps and the cross-epoch [touchCount] histogram.
 */
class TabuBook private constructor(
    problem: Problem,
    private var denseStamps: LongArray?,
    private var activity: SearchActivity,
) {
    constructor(problem: Problem) : this(
        problem, LongArray(slots(problem)), SearchActivity(IntArray(slots(problem))),
    )

    internal companion object {
        private fun slots(problem: Problem): Int = problem.numBoolVars + problem.numIntVars + problem.numRealVars

        fun preparation(problem: Problem, compact: Boolean): Sequence<TabuBook?> = sequence {
            val size = slots(problem)
            val lastTouched = if (compact) null else LongArray(size)
            yield(null)
            val touches = if (compact) SearchActivity(size) else SearchActivity(IntArray(size))
            yield(TabuBook(problem, lastTouched, touches))
        }
    }

    private val slots = slots(problem)
    private var sparseStamps = if (denseStamps == null) MutableIntLongMap() else null
    private val numBoolVars: Int = problem.numBoolVars
    private val numDiscreteVars: Int = problem.numBoolVars + problem.numIntVars

    /** Step at which each variable last moved. Bool ids come first, followed by ints and reals. */
    val lastTouched: LongArray
        get() = denseStamps ?: LongArray(slots).also { array ->
            sparseStamps?.forEach { slot, stamp -> array[slot] = stamp }
            denseStamps = array
            sparseStamps = null
        }

    /** Moves applied to each variable across the whole run, indexed like [lastTouched]. */
    val touchCount: IntArray get() = activity.array()

    /** Accepted-move counter, the clock [lastTouched] is stamped with. */
    var step: Long = 0L
        internal set

    internal fun reset() {
        denseStamps?.fill(0L)
        sparseStamps?.clear()
        step = 0L
    }

    internal fun stamp(slot: Int): Long {
        denseStamps?.let { return it[slot] }
        if (slot !in 0 until slots) throw IndexOutOfBoundsException("Tabu slot $slot outside $slots coordinates")
        return checkNotNull(sparseStamps).getOrDefault(slot, 0L)
    }

    internal fun setStamp(slot: Int, stamp: Long) {
        val dense = denseStamps
        if (dense != null) {
            dense[slot] = stamp
            return
        }
        val sparse = checkNotNull(sparseStamps)
        if (stamp == 0L) sparse.remove(slot) else sparse.put(slot, stamp)
        if (sparse.size > slots / 4) lastTouched
    }

    internal fun touches(slot: Int): Int = activity[slot]

    internal fun setTouches(slot: Int, count: Int) {
        activity[slot] = count
    }

    internal fun snapshotActivity(): SearchActivity = activity.copy()

    internal fun restoreActivity(snapshot: SearchActivity): Sequence<Unit> = sequence {
        if (snapshot.size == activity.size) yieldAll(snapshot.copyInto(activity))
    }

    /** True iff [move]'s var moved within the last [tenure] accepted moves; a compound is tabu when any part is. */
    fun isTaboo(move: Move, tenure: Int): Boolean {
        if (tenure <= 0) return false
        return when (move) {
            is Move.BoolFlip -> isTabooSlot(move.varId, tenure)
            is Move.IntSet -> isTabooSlot(numBoolVars + move.varId, tenure)
            is Move.RealSet -> isTabooSlot(numDiscreteVars + move.varId, tenure)
            is Move.Compound -> move.parts.any { isTaboo(it, tenure) }
        }
    }

    private fun isTabooSlot(slot: Int, tenure: Int): Boolean {
        val touched = stamp(slot)
        return touched != 0L && step - touched < tenure
    }
}

internal class SearchActivity private constructor(
    val size: Int,
    private var dense: IntArray?,
    private var sparse: MutableIntIntMap?,
) {
    constructor(size: Int) : this(size, null, MutableIntIntMap())
    constructor(array: IntArray) : this(array.size, array, null)

    operator fun get(slot: Int): Int = dense?.get(slot) ?: checkNotNull(sparse).getOrDefault(slot, 0)

    operator fun set(slot: Int, count: Int) {
        val array = dense
        if (array != null) {
            array[slot] = count
            return
        }
        val entries = checkNotNull(sparse)
        if (count == 0) entries.remove(slot) else entries.put(slot, count)
        if (entries.size > size / 8) array()
    }

    fun array(): IntArray = dense ?: IntArray(size).also { array ->
        sparse?.forEach { slot, count -> array[slot] = count }
        dense = array
        sparse = null
    }

    fun copyInto(target: SearchActivity): Sequence<Unit> = sequence {
        val array = dense
        if (array != null) {
            val destination = target.array()
            for (from in array.indices step INITIALIZATION_BATCH) {
                array.copyInto(destination, from, from, minOf(from + INITIALIZATION_BATCH, array.size))
                yield(Unit)
            }
        } else {
            target.clear()
            var visits = 0
            checkNotNull(sparse).forEach { slot, count ->
                target[slot] = count
                if (++visits % INITIALIZATION_BATCH == 0) yield(Unit)
            }
        }
    }

    private fun clear() {
        dense?.fill(0)
        sparse?.clear()
    }

    fun copy(): SearchActivity {
        dense?.let { return SearchActivity(it.copyOf()) }
        val entries = checkNotNull(sparse)
        val copy = MutableIntIntMap(entries.size)
        entries.forEach { slot, count -> copy.put(slot, count) }
        return SearchActivity(size, null, copy)
    }
}
