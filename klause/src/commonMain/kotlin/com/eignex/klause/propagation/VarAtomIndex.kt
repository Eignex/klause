package com.eignex.klause.propagation

import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.LongArrayList

// Per-var atom index, segregated by kind and sorted ascending by threshold. A bound
// move flips a contiguous threshold range per kind, so wakeups visit exactly the
// flipped atoms via binary search.
internal class VarAtomIndex {
    private val runs = arrayOfNulls<AtomRun>(AtomKind.entries.size)
    internal val ge get() = runs[AtomKind.GE.ordinal]
    internal val le get() = runs[AtomKind.LE.ordinal]
    internal val eq get() = runs[AtomKind.EQ.ordinal]

    fun insert(kind: AtomKind, k: Long, id: Int) {
        val run = runs[kind.ordinal] ?: AtomRun().also { runs[kind.ordinal] = it }
        run.insert(k, id)
    }

    fun find(kind: AtomKind, k: Long): Int = runs[kind.ordinal]?.find(k) ?: -1

    fun hasCrossedMin(oldMin: Long, newMin: Long): Boolean =
        ge?.hasInRange(oldMin + 1, newMin - 1) == true ||
            le?.hasInRange(oldMin, newMin - 1) == true ||
            eq?.hasInRange(oldMin, newMin - 1) == true

    fun hasCrossedMax(newMax: Long, oldMax: Long): Boolean =
        le?.hasInRange(newMax + 1, oldMax - 1) == true ||
            ge?.hasInRange(newMax + 1, oldMax) == true ||
            eq?.hasInRange(newMax + 1, oldMax) == true
}

// One kind's `(threshold → atom id)` run: a sorted main array plus a small sorted staging buffer.
// Staging avoids quadratic middle inserts; range reads walk both arrays without forcing a merge.
internal class AtomRun {
    internal val mainKeys = LongArrayList()
    internal val mainIds = IntArrayList()
    internal val pendKeys = LongArrayList()
    internal val pendIds = IntArrayList()

    fun insert(k: Long, id: Int) {
        val at = pendKeys.lowerBound(k)
        pendKeys.insertAt(at, k)
        pendIds.insertAt(at, id)
        if (pendKeys.size >= mergeThreshold()) merge()
    }

    fun find(k: Long): Int {
        val at = mainKeys.lowerBound(k)
        if (at < mainKeys.size && mainKeys[at] == k) return mainIds[at]
        val p = pendKeys.lowerBound(k)
        return if (p < pendKeys.size && pendKeys[p] == k) pendIds[p] else -1
    }

    fun hasInRange(from: Long, to: Long): Boolean {
        if (to < from) return false
        if (mainKeys.size > 0) {
            val i = mainKeys.lowerBound(from)
            if (i < mainKeys.size && mainKeys[i] <= to) return true
        }
        if (pendKeys.size > 0) {
            val j = pendKeys.lowerBound(from)
            if (j < pendKeys.size && pendKeys[j] <= to) return true
        }
        return false
    }

    fun below(k: Long): Int {
        val i = mainKeys.lowerBound(k)
        val j = pendKeys.lowerBound(k)
        if (i == 0 && j == 0) return -1
        if (j == 0) return mainIds[i - 1]
        if (i == 0) return pendIds[j - 1]
        return if (mainKeys[i - 1] >= pendKeys[j - 1]) mainIds[i - 1] else pendIds[j - 1]
    }

    fun above(k: Long): Int {
        var i = mainKeys.lowerBound(k)
        while (i < mainKeys.size && mainKeys[i] <= k) i++
        var j = pendKeys.lowerBound(k)
        while (j < pendKeys.size && pendKeys[j] <= k) j++
        val hasMain = i < mainKeys.size
        val hasPend = j < pendKeys.size
        if (!hasMain && !hasPend) return -1
        if (!hasPend) return mainIds[i]
        if (!hasMain) return pendIds[j]
        return if (mainKeys[i] <= pendKeys[j]) mainIds[i] else pendIds[j]
    }

    private fun mergeThreshold(): Int {
        var s = ATOM_MIN_PENDING
        while (s * s < mainKeys.size) s++
        return s
    }

    private fun merge() {
        val p = pendKeys.size
        if (p == 0) return
        val n = mainKeys.size
        var i = n - 1
        var j = p - 1
        var w = n + p - 1
        repeat(p) {
            mainKeys.add(0L)
            mainIds.add(0)
        }
        while (j >= 0) {
            if (i >= 0 && mainKeys[i] > pendKeys[j]) {
                mainKeys[w] = mainKeys[i]
                mainIds[w] = mainIds[i]
                i--
            } else {
                mainKeys[w] = pendKeys[j]
                mainIds[w] = pendIds[j]
                j--
            }
            w--
        }
        pendKeys.clear()
        pendIds.clear()
    }
}

// Walks the main run and the staging buffer in lockstep, so a scan never forces a merge.
internal inline fun AtomRun?.visitRange(from: Long, to: Long, action: (atomId: Int) -> Unit) {
    if (this == null || to < from) return
    var i = mainKeys.lowerBound(from)
    var j = pendKeys.lowerBound(from)
    while (true) {
        val hasMain = i < mainKeys.size && mainKeys[i] <= to
        val hasPend = j < pendKeys.size && pendKeys[j] <= to
        if (!hasMain && !hasPend) return
        if (!hasPend || (hasMain && mainKeys[i] <= pendKeys[j])) {
            action(mainIds[i])
            i++
        } else {
            action(pendIds[j])
            j++
        }
    }
}
