package com.eignex.klause.bnb

import com.eignex.util.numbers.BigFraction

/**
 * Open-node frontier for branch-and-bound with a binary min-heap ordered by dual bound (best-bound),
 * breaking ties by pseudocost estimate and node id.
 *
 * Restarts never discard open nodes: a restart simply returns any active plunge candidate to the heap
 * and selects the global best-bound node. The persistent global dual bound is the minimum over all open
 * nodes (and any active node), updated monotonically and retained across restarts and incumbents.
 */
internal class BnbTree(private val dfsTieBreak: Boolean = false) {
    private var heap = arrayOfNulls<BnbNode>(64)
    private var count = 0
    private var nextId = 1L

    var globalDualBound: Double = Double.NEGATIVE_INFINITY
        private set

    var globalExactDualBound: BigFraction? = null
        private set

    val openCount: Int get() = count
    val isEmpty: Boolean get() = count == 0

    fun allocateId(): Long = nextId++

    fun push(node: BnbNode) {
        if (count == heap.size) {
            heap = heap.copyOf(heap.size * 2)
        }
        heap[count] = node
        siftUp(count)
        count++
    }

    fun peek(): BnbNode? = if (count == 0) null else heap[0]

    fun popBestBound(): BnbNode? {
        if (count == 0) return null
        val best = heap[0]
        count--
        val last = heap[count]
        heap[count] = null
        if (count > 0) {
            heap[0] = last
            siftDown(0)
        }
        return best
    }

    /**
     * Recompute and monotonically tighten the global dual bound from the open frontier,
     * [activeDualBound], and [activeExactDualBound]. Never decreases across restarts or incumbents.
     */
    fun refreshDualBound(
        activeDualBound: Double = Double.POSITIVE_INFINITY,
        activeExactDualBound: BigFraction? = null,
    ): Boolean {
        val openMin = heap[0]?.dualBound ?: Double.POSITIVE_INFINITY
        val frontierMin = minOf(openMin, activeDualBound)
        var improved = false
        if (frontierMin.isFinite() && frontierMin > globalDualBound) {
            globalDualBound = frontierMin
            improved = true
        }
        if (count == 0) {
            if (activeExactDualBound != null) {
                val prev = globalExactDualBound
                if (prev == null || activeExactDualBound > prev) {
                    globalExactDualBound = activeExactDualBound
                    improved = true
                }
            }
        } else {
            var minExact: BigFraction? = activeExactDualBound
            var allExact = activeExactDualBound != null || activeDualBound == Double.POSITIVE_INFINITY
            if (allExact) {
                for (i in 0 until count) {
                    val exact = heap[i]?.exactDualBound
                    if (exact == null) {
                        allExact = false
                        break
                    }
                    if (minExact == null || exact < minExact) {
                        minExact = exact
                    }
                }
            }
            if (allExact && minExact != null) {
                val prev = globalExactDualBound
                if (prev == null || minExact > prev) {
                    globalExactDualBound = minExact
                    improved = true
                }
            }
        }
        return improved
    }

    /**
     * Eagerly prune open nodes whose dual bound is already at or above [cutoff] (within [tolerance]).
     * Returns the number of pruned nodes and invokes [onPruned] for each removed node.
     */
    fun pruneByCutoff(cutoff: Double, tolerance: Double, onPruned: (BnbNode) -> Unit = {}): Int {
        if (!cutoff.isFinite() || count == 0) return 0
        var pruned = 0
        var write = 0
        for (read in 0 until count) {
            val node = checkNotNull(heap[read])
            if (node.dualBound >= cutoff - tolerance) {
                pruned++
                onPruned(node)
            } else {
                heap[write++] = node
            }
        }
        for (i in write until count) heap[i] = null
        if (pruned > 0) {
            count = write
            for (i in (count / 2) - 1 downTo 0) siftDown(i)
        }
        return pruned
    }

    fun clear() {
        for (i in 0 until count) heap[i] = null
        count = 0
    }

    private fun compare(a: BnbNode, b: BnbNode): Int {
        val db = a.dualBound.compareTo(b.dualBound)
        if (db != 0) return db
        val estA = if (a.estimate.isFinite()) a.estimate else a.dualBound
        val estB = if (b.estimate.isFinite()) b.estimate else b.dualBound
        val eb = estA.compareTo(estB)
        if (eb != 0) return eb
        if (dfsTieBreak) {
            val dd = b.depth.compareTo(a.depth)
            if (dd != 0) return dd
            return b.id.compareTo(a.id)
        }
        return a.id.compareTo(b.id)
    }

    private fun siftUp(start: Int) {
        var idx = start
        val item = checkNotNull(heap[idx])
        while (idx > 0) {
            val parentIdx = (idx - 1) ushr 1
            val parent = checkNotNull(heap[parentIdx])
            if (compare(item, parent) >= 0) break
            heap[idx] = parent
            idx = parentIdx
        }
        heap[idx] = item
    }

    private fun siftDown(start: Int) {
        var idx = start
        val item = checkNotNull(heap[idx])
        val half = count ushr 1
        while (idx < half) {
            var childIdx = (idx shl 1) + 1
            var child = checkNotNull(heap[childIdx])
            val rightIdx = childIdx + 1
            if (rightIdx < count) {
                val right = checkNotNull(heap[rightIdx])
                if (compare(right, child) < 0) {
                    childIdx = rightIdx
                    child = right
                }
            }
            if (compare(item, child) <= 0) break
            heap[idx] = child
            idx = childIdx
        }
        heap[idx] = item
    }
}
