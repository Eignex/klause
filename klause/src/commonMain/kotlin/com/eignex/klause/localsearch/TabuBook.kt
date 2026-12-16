package com.eignex.klause.localsearch

import com.eignex.klause.ir.Problem
import com.eignex.util.collections.MutableIntIntMap
import com.eignex.util.collections.MutableIntLongMap

/**
 * Tabu and activity bookkeeping that [LocalSearchState]'s apply path advances. Boolean slots come
 * first, then integer and real slots. Activity counts survive a tabu reset.
 */
class TabuBook private constructor(
    problem: Problem,
    private var denseStamps: LongArray?,
    private var denseCounts: IntArray?,
) {
    constructor(problem: Problem) : this(problem, LongArray(slotCount(problem)), IntArray(slotCount(problem)))

    private val slots = slotCount(problem)
    private var sparseStamps = if (denseStamps == null) MutableIntLongMap() else null
    private var sparseCounts = if (denseCounts == null) MutableIntIntMap() else null

    /** Step at which each variable last moved, reset with the tabu window. */
    val lastTouched: LongArray
        get() {
            denseStamps?.let { return it }
            val out = LongArray(slots)
            checkNotNull(sparseStamps).forEach { slot, step -> out[slot] = step }
            sparseStamps = null
            denseStamps = out
            return out
        }

    /** Moves applied to each variable across the whole run, indexed like [lastTouched]. */
    val touchCount: IntArray
        get() {
            denseCounts?.let { return it }
            val out = IntArray(slots)
            checkNotNull(sparseCounts).forEach { slot, count -> out[slot] = count }
            sparseCounts = null
            denseCounts = out
            return out
        }

    internal companion object {
        private fun slotCount(problem: Problem): Int = problem.numBoolVars + problem.numIntVars + problem.numRealVars

        fun preparation(problem: Problem, sparse: Boolean): Sequence<TabuBook?> = sequence {
            val slots = slotCount(problem)
            val stamps = if (sparse) null else LongArray(slots)
            yield(null)
            val counts = if (sparse) null else IntArray(slots)
            yield(TabuBook(problem, stamps, counts))
        }
    }

    private val numBoolVars: Int = problem.numBoolVars
    private val numDiscreteVars: Int = problem.numBoolVars + problem.numIntVars

    /** Accepted-move counter, the clock [lastTouched] is stamped with. */
    var step: Long = 0L
        internal set

    internal fun reset() {
        denseStamps?.fill(0L) ?: checkNotNull(sparseStamps).clear()
        step = 0L
    }

    internal fun stamp(slot: Int): Long = denseStamps?.get(slot) ?: checkNotNull(sparseStamps).getOrDefault(slot, 0L)

    internal fun count(slot: Int): Int = denseCounts?.get(slot) ?: checkNotNull(sparseCounts).getOrDefault(slot, 0)

    // Use dense columns as activity approaches the hash tables' space cost.
    internal fun setStamp(slot: Int, value: Long) {
        val stamps = denseStamps
        if (stamps != null) {
            stamps[slot] = value
        } else if (value == 0L) {
            checkNotNull(sparseStamps).remove(slot)
        } else {
            val sparse = checkNotNull(sparseStamps)
            sparse.put(slot, value)
            if (sparse.size > slots / 8) lastTouched
        }
    }

    internal fun setCount(slot: Int, value: Int) {
        val counts = denseCounts
        if (counts != null) {
            counts[slot] = value
        } else if (value == 0) {
            checkNotNull(sparseCounts).remove(slot)
        } else {
            val sparse = checkNotNull(sparseCounts)
            sparse.put(slot, value)
            if (sparse.size > slots / 8) touchCount
        }
    }

    internal fun mark(slot: Int) {
        setStamp(slot, step)
        val old = count(slot)
        if (old < Int.MAX_VALUE) setCount(slot, old + 1)
    }

    internal fun captureActivity(): TabuActivity {
        denseCounts?.let { return TabuActivity.dense(it.copyOf()) }
        val sparse = checkNotNull(sparseCounts)
        val used = IntArray(sparse.size)
        val counts = IntArray(used.size)
        var index = 0
        sparse.forEach { slot, count ->
            used[index] = slot
            counts[index++] = count
        }
        return TabuActivity(slots, used, counts)
    }

    internal fun restoreActivity(activity: TabuActivity): Sequence<Unit> = sequence {
        if (slots != activity.size) return@sequence
        if (activity.sparse) {
            denseCounts?.fill(0) ?: checkNotNull(sparseCounts).clear()
            yieldAll(activity.restoreSteps(::setCount))
        } else {
            val source = activity.array()
            val target = touchCount
            for (from in source.indices step INITIALIZATION_BATCH) {
                source.copyInto(target, from, from, minOf(from + INITIALIZATION_BATCH, slots))
                yield(Unit)
            }
        }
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
        if (touched == 0L) return false
        return step - touched < tenure
    }
}
