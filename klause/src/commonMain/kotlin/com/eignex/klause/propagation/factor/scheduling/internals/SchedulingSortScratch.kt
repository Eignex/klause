package com.eignex.klause.propagation.factor.scheduling.internals

import com.eignex.klause.factor.scheduling.internals.CumulativeThetaTree
import com.eignex.klause.propagation.PropagationState
import com.eignex.util.arrays.argsortBy

// A sweep borrows the first n indices until the next sort. Explanations can run inside
// a sweep and must keep their own orders.
internal class SchedulingSortScratch(val capacity: Int) {
    private val order = IntArray(capacity)
    private val scratch = IntArray(capacity)
    private var ranks: IntArray? = null

    inline fun sort(n: Int, compare: (Int, Int) -> Int): IntArray = argsortBy(n, order, scratch, compare)

    fun byTime(times: LongArray): IntArray = sort(times.size) { a, b -> times[a].compareTo(times[b]) }

    fun prepareSweep(tree: CumulativeThetaTree, ests: LongArray, lcts: LongArray): IntArray {
        tree.setTasksByStart(byTime(ests))
        return byTime(lcts)
    }

    // The completion order stays live while Ω ranks are read. Only the other buffer is free.
    fun descendingStartRanks(lctOrder: IntArray, ests: LongArray): IntArray {
        val spare = if (lctOrder === order) scratch else order
        val indices = ranks ?: IntArray(capacity).also { ranks = it }
        return argsortBy(ests.size, indices, spare) { a, b -> ests[lctOrder[b]].compareTo(ests[lctOrder[a]]) }
    }
}

internal fun PropagationState.schedulingSort(size: Int): SchedulingSortScratch {
    val current = schedulingSortScratch
    if (current != null && current.capacity >= size) return current
    val capacity = maxOf(size, (current?.capacity ?: 0) * 2)
    return SchedulingSortScratch(capacity).also { schedulingSortScratch = it }
}
