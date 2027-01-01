package com.eignex.klause.solver.search

import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.siftHeapDown
import com.eignex.util.collections.siftHeapUp

// Level-indexed FIFO buckets paired with a max-heap of non-empty trigger levels so shallow backtracks skip untouched
// lower levels in O(1). [levelOfClause] records each clause's highest active trigger level (0 when absent) to suppress
// duplicate entries and filter superseded ones.
internal class DeferredWatchRecheckQueue {
    private val byLevel = ArrayList<IntArrayList?>()
    private val activeLevels = IntArrayList()
    private val dueLevels = IntArrayList()
    private var levelOfClause = IntArray(0)
    private val entries = QueueSweep()
    private var sweepLevel = 0
    private var levelPaid = false

    private fun hasDueAbove(decisionLevel: Int): Boolean =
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
        while (hasDueAbove(decisionLevel)) {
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

    private fun popMaxLevel(): Int {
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
