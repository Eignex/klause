package com.eignex.klause.bnb

import com.eignex.util.numbers.BigFraction
import kotlin.math.nextUp

internal fun isBoundPruned(
    nodeBound: Double,
    nodeExactBound: BigFraction?,
    cutoff: Double,
    exactCutoff: BigFraction?,
    tolerance: Double,
): Boolean {
    if (!cutoff.isFinite() && exactCutoff == null) return false
    if (exactCutoff != null && nodeExactBound != null) {
        return nodeExactBound >= exactCutoff
    }
    if (exactCutoff != null && tolerance == 0.0) {
        return nodeBound.isFinite() && cutoff.isFinite() && nodeBound >= cutoff.nextUp()
    }
    return cutoff.isFinite() && nodeBound >= cutoff - tolerance
}

// Open-node frontier for branch-and-bound with a binary min-heap ordered by dual bound (best-bound),
// breaking ties by pseudocost estimate and node id.
//
// Restarts never discard open nodes: a restart simply returns any active plunge candidate to the heap
// and selects the global best-bound node. The persistent global dual bound is the minimum over all open
// nodes (and any active node), updated monotonically and retained across restarts and incumbents.
internal class BnbTree(private val dfsTieBreak: Boolean = false) {
    private var heap = arrayOfNulls<BnbNode>(64)
    private var count = 0
    private var exactNodesCount = 0

    // Secondary min-heap indexed by exactDualBound so refreshDualBound reads the exact frontier minimum in O(1)
    // without changing primary best-bound ordering or allocating anything in numerical mode.
    private var primaryToExact = IntArray(0)
    private var exactToPrimary = IntArray(0)
    private var nextId = 1L

    var globalDualBound: Double = Double.NEGATIVE_INFINITY
        private set

    var globalExactDualBound: BigFraction? = null
        private set

    val openCount: Int get() = count
    val isEmpty: Boolean get() = count == 0

    fun allocateId(): Long = nextId++

    fun peekBestBound(): BnbNode? = if (count == 0) null else heap[0]

    fun stealBestBound(): BnbNode? = popBestBound()

    fun push(node: BnbNode) {
        if (count == heap.size) {
            heap = heap.copyOf(heap.size * 2)
            if (primaryToExact.isNotEmpty()) {
                val oldSize = primaryToExact.size
                primaryToExact = primaryToExact.copyOf(heap.size)
                primaryToExact.fill(-1, oldSize, heap.size)
            }
        }
        val insertIdx = count
        heap[insertIdx] = node
        if (primaryToExact.isNotEmpty()) {
            primaryToExact[insertIdx] = -1
        }
        count++
        val finalPrimaryIdx = siftUp(insertIdx)
        if (node.exactDualBound != null) {
            insertExact(finalPrimaryIdx)
        }
    }

    fun popBestBound(): BnbNode? {
        if (count == 0) return null
        val best = checkNotNull(heap[0])
        if (exactNodesCount > 0) {
            val bestExact = primaryToExact[0]
            if (bestExact >= 0) {
                removeExactAt(bestExact)
            }
        }
        count--
        val last = heap[count]
        heap[count] = null
        val lastExact = if (primaryToExact.isNotEmpty()) {
            primaryToExact[count].also { primaryToExact[count] = -1 }
        } else {
            -1
        }
        if (count > 0) {
            heap[0] = last
            if (primaryToExact.isNotEmpty()) {
                primaryToExact[0] = lastExact
                if (lastExact >= 0) exactToPrimary[lastExact] = 0
            }
            siftDown(0)
        }
        return best
    }

    // Recompute and monotonically tighten the global dual bound from the open frontier,
    // `activeDualBound`, and `activeExactDualBound`. Never decreases across restarts or incumbents.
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
        } else if (exactNodesCount == count) {
            val allExact = activeExactDualBound != null || activeDualBound == Double.POSITIVE_INFINITY
            if (allExact) {
                val openMinExact = exactBoundAt(exactToPrimary[0])
                val frontierMinExact = if (activeExactDualBound != null && activeExactDualBound < openMinExact) {
                    activeExactDualBound
                } else {
                    openMinExact
                }
                val prev = globalExactDualBound
                if (prev == null || frontierMinExact > prev) {
                    globalExactDualBound = frontierMinExact
                    improved = true
                }
            }
        }
        return improved
    }

    // Eagerly prune open nodes whose dual bound is already at or above `cutoff` (within `tolerance`).
    // Returns the number of pruned nodes and invokes `onPruned` for each removed node.
    fun pruneByCutoff(
        cutoff: Double,
        tolerance: Double,
        exactCutoff: BigFraction? = null,
        onPruned: (BnbNode) -> Unit = {},
    ): Int {
        if ((!cutoff.isFinite() && exactCutoff == null) || count == 0) return 0
        return pruneWhere(
            predicate = { node ->
                isBoundPruned(node.dualBound, node.exactDualBound, cutoff, exactCutoff, tolerance)
            },
            onPruned = onPruned,
        )
    }

    // Eagerly prune every open node matching `predicate`, restoring the min-heap invariant in linear time.
    fun pruneWhere(
        predicate: (BnbNode) -> Boolean,
        onPruned: (BnbNode) -> Unit = {},
    ): Int {
        if (count == 0) return 0
        var pruned = 0
        var write = 0
        for (read in 0 until count) {
            val node = checkNotNull(heap[read])
            if (predicate(node)) {
                pruned++
                onPruned(node)
            } else {
                heap[write++] = node
            }
        }
        for (i in write until count) heap[i] = null
        if (pruned > 0) {
            count = write
            val hadExact = exactNodesCount > 0
            exactNodesCount = 0
            for (i in (count / 2) - 1 downTo 0) siftDown(i)
            if (hadExact) rebuildExactHeap()
        }
        return pruned
    }

    // Raise every open node's dual bound to at least `(floor, exactFloor)` after root reprocessing.
    fun raiseOpenDualBounds(floor: Double, exactFloor: BigFraction? = null): Boolean {
        if (count == 0 || (!floor.isFinite() && exactFloor == null)) return false
        var anyChanged = false
        for (i in 0 until count) {
            val node = checkNotNull(heap[i])
            if (node.raiseDualBound(floor, exactFloor)) {
                anyChanged = true
            }
        }
        if (anyChanged) {
            val hasExact = exactNodesCount > 0 || exactFloor != null
            exactNodesCount = 0
            for (i in (count / 2) - 1 downTo 0) siftDown(i)
            if (hasExact) rebuildExactHeap()
        }
        return anyChanged
    }

    fun clear() {
        for (i in 0 until count) heap[i] = null
        if (primaryToExact.isNotEmpty()) primaryToExact.fill(-1, 0, count)
        count = 0
        exactNodesCount = 0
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

    private fun siftUp(start: Int): Int {
        var idx = start
        val item = checkNotNull(heap[idx])
        val trackExact = exactNodesCount > 0
        val itemExact = if (trackExact) primaryToExact[idx] else -1
        while (idx > 0) {
            val parentIdx = (idx - 1) ushr 1
            val parent = checkNotNull(heap[parentIdx])
            if (compare(item, parent) >= 0) break
            heap[idx] = parent
            if (trackExact) {
                val parentExact = primaryToExact[parentIdx]
                primaryToExact[idx] = parentExact
                if (parentExact >= 0) exactToPrimary[parentExact] = idx
            }
            idx = parentIdx
        }
        heap[idx] = item
        if (trackExact) {
            primaryToExact[idx] = itemExact
            if (itemExact >= 0) exactToPrimary[itemExact] = idx
        }
        return idx
    }

    private fun siftDown(start: Int) {
        var idx = start
        val item = checkNotNull(heap[idx])
        val trackExact = exactNodesCount > 0
        val itemExact = if (trackExact) primaryToExact[idx] else -1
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
            if (trackExact) {
                val childExact = primaryToExact[childIdx]
                primaryToExact[idx] = childExact
                if (childExact >= 0) exactToPrimary[childExact] = idx
            }
            idx = childIdx
        }
        heap[idx] = item
        if (trackExact) {
            primaryToExact[idx] = itemExact
            if (itemExact >= 0) exactToPrimary[itemExact] = idx
        }
    }

    private fun exactBoundAt(primaryIdx: Int): BigFraction = checkNotNull(heap[primaryIdx]?.exactDualBound)

    private fun insertExact(primaryIdx: Int) {
        if (primaryToExact.size < heap.size) {
            val oldSize = primaryToExact.size
            primaryToExact = primaryToExact.copyOf(heap.size)
            primaryToExact.fill(-1, oldSize, heap.size)
        }
        if (exactNodesCount == exactToPrimary.size) {
            val newCap = if (exactToPrimary.isEmpty()) 64 else exactToPrimary.size * 2
            exactToPrimary = exactToPrimary.copyOf(newCap)
        }
        val exactIdx = exactNodesCount++
        exactToPrimary[exactIdx] = primaryIdx
        primaryToExact[primaryIdx] = exactIdx
        exactSiftUp(exactIdx)
    }

    private fun removeExactAt(exactIdx: Int) {
        val removedPrimary = exactToPrimary[exactIdx]
        primaryToExact[removedPrimary] = -1
        exactNodesCount--
        if (exactIdx == exactNodesCount) return
        val movedPrimary = exactToPrimary[exactNodesCount]
        exactToPrimary[exactIdx] = movedPrimary
        primaryToExact[movedPrimary] = exactIdx
        if (exactIdx > 0 && exactBoundAt(movedPrimary) < exactBoundAt(exactToPrimary[(exactIdx - 1) ushr 1])) {
            exactSiftUp(exactIdx)
        } else {
            exactSiftDown(exactIdx)
        }
    }

    private fun rebuildExactHeap() {
        var exactCount = 0
        for (i in 0 until count) {
            if (heap[i]?.exactDualBound != null) exactCount++
        }
        exactNodesCount = exactCount
        if (exactCount == 0) {
            if (primaryToExact.isNotEmpty()) primaryToExact.fill(-1)
            return
        }
        if (primaryToExact.size < heap.size) {
            primaryToExact = IntArray(heap.size) { -1 }
        } else {
            primaryToExact.fill(-1)
        }
        if (exactToPrimary.size < exactCount) {
            var newCap = if (exactToPrimary.isEmpty()) 64 else exactToPrimary.size
            while (newCap < exactCount) newCap *= 2
            exactToPrimary = IntArray(newCap)
        }
        var e = 0
        for (p in 0 until count) {
            if (heap[p]?.exactDualBound != null) {
                exactToPrimary[e] = p
                primaryToExact[p] = e
                e++
            }
        }
        for (i in (exactNodesCount / 2) - 1 downTo 0) {
            exactSiftDown(i)
        }
    }

    private fun exactSiftUp(start: Int) {
        var idx = start
        val itemPrimary = exactToPrimary[idx]
        val itemBound = exactBoundAt(itemPrimary)
        while (idx > 0) {
            val parentIdx = (idx - 1) ushr 1
            val parentPrimary = exactToPrimary[parentIdx]
            if (itemBound >= exactBoundAt(parentPrimary)) break
            exactToPrimary[idx] = parentPrimary
            primaryToExact[parentPrimary] = idx
            idx = parentIdx
        }
        exactToPrimary[idx] = itemPrimary
        primaryToExact[itemPrimary] = idx
    }

    private fun exactSiftDown(start: Int) {
        var idx = start
        val itemPrimary = exactToPrimary[idx]
        val itemBound = exactBoundAt(itemPrimary)
        val half = exactNodesCount ushr 1
        while (idx < half) {
            var childIdx = (idx shl 1) + 1
            var childPrimary = exactToPrimary[childIdx]
            var childBound = exactBoundAt(childPrimary)
            val rightIdx = childIdx + 1
            if (rightIdx < exactNodesCount) {
                val rightPrimary = exactToPrimary[rightIdx]
                val rightBound = exactBoundAt(rightPrimary)
                if (rightBound < childBound) {
                    childIdx = rightIdx
                    childPrimary = rightPrimary
                    childBound = rightBound
                }
            }
            if (itemBound <= childBound) break
            exactToPrimary[idx] = childPrimary
            primaryToExact[childPrimary] = idx
            idx = childIdx
        }
        exactToPrimary[idx] = itemPrimary
        primaryToExact[itemPrimary] = idx
    }
}
