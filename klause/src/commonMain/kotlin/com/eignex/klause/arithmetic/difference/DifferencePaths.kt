package com.eignex.klause.arithmetic.difference

import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.siftHeapDown
import com.eignex.klause.util.siftHeapUp
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntIndexedCollection
import com.eignex.util.numbers.addExactOrNull
import com.eignex.util.numbers.subExactOrNull
import kotlin.jvm.JvmField

internal enum class DifferencePathCompletion { Completed, Abandoned, Declined }

internal class DifferencePathEdges(
    val source: IntArray,
    val target: IntArray,
    val weight: LongArray,
    val adjacencyStart: IntArray,
    val adjacencyEdge: IntArray,
)

// Stamped node marks and the predecessor tree of one shortest-path query. Subclasses own its distances and queue.
internal open class DifferencePathTree(size: Int) {
    val predecessor = IntArray(size)
    private val reached = IntArray(size)
    private val settled = IntArray(size)
    private val needed = IntArray(size)
    var origin = -1
        private set
    var completion = DifferencePathCompletion.Declined
    private var stamp = 0

    // Returns how many distinct `endpoints` the query has to settle.
    protected fun plant(source: Int, endpoints: IntIndexedCollection, stop: ExecutionControl): Int {
        val accounting = stop.accounting
        completion = DifferencePathCompletion.Declined
        if (stamp == Int.MAX_VALUE) {
            accounting?.charge(reached.size * 3L)
            reached.fill(0)
            settled.fill(0)
            needed.fill(0)
            stamp = 0
        }
        stamp++
        origin = source
        var pending = 0
        for (i in 0 until endpoints.size) {
            val node = endpoints[i]
            accounting?.charge(1)
            if (needed[node] == stamp) continue
            needed[node] = stamp
            pending++
        }
        predecessor[source] = -1
        reached[source] = stamp
        return pending
    }

    fun settle(node: Int): Boolean {
        settled[node] = stamp
        return needed[node] == stamp
    }

    fun settled(node: Int): Boolean = settled[node] == stamp
    fun reached(node: Int): Boolean = reached[node] == stamp
    fun reach(node: Int) {
        reached[node] = stamp
    }

    @Suppress("ReturnCount")
    fun pathTo(node: Int, source: IntArray, stop: ExecutionControl = ExecutionControl.Never): IntArray? {
        if (completion != DifferencePathCompletion.Completed || !settled(node)) return null
        val accounting = stop.accounting
        accounting?.charge(predecessor.size.toLong())
        if (stop()) return null
        val path = IntArrayList()
        var current = node
        while (current != origin) {
            accounting?.charge(1)
            if (stop() || path.size >= predecessor.size) return null
            val edge = predecessor[current]
            if (edge !in source.indices) return null
            path.add(edge)
            current = source[edge]
        }
        accounting?.charge(path.size.toLong())
        return if (stop()) null else path.toIntArray()
    }
}

internal class DifferencePathScratch(size: Int) : DifferencePathTree(size) {
    val distance = LongArray(size)
    val heap = DifferenceLongHeap(size)

    fun begin(source: Int, endpoints: IntIndexedCollection, stop: ExecutionControl): Int {
        val pending = plant(source, endpoints, stop)
        heap.clear(stop)
        distance[source] = 0L
        heap.push(source, 0L, stop)
        return pending
    }
}

// The Dijkstra loop of a begun query: settles nodes in `takeNearest` order and relaxes each one's outgoing edges
// until the queue is empty or `endpoints` needed nodes are settled.
internal inline fun DifferencePathTree.settleEndpoints(
    endpoints: Int,
    queue: DifferenceNodeHeap,
    stop: ExecutionControl,
    takeNearest: () -> Int,
    relax: (Int) -> Unit,
): DifferencePathCompletion {
    val accounting = stop.accounting
    var pending = endpoints
    while (!queue.isEmpty() && pending > 0) {
        if (stop()) return DifferencePathCompletion.Abandoned.also { completion = it }
        accounting?.charge(1)
        val node = takeNearest()
        if (settle(node)) pending--
        relax(node)
    }
    val result = if (stop()) DifferencePathCompletion.Abandoned else DifferencePathCompletion.Completed
    completion = result
    return result
}

// Dijkstra shortest paths from `origin` over reduced weights `w(e) + potential(u) - potential(v)`, which
// are non-negative under a feasible `potential` (D. B. Johnson, "Efficient algorithms for shortest paths in
// sparse networks", J. ACM 24(1), 1977, https://doi.org/10.1145/321992.321993; E. W. Dijkstra, "A note on
// two problems in connexion with graphs", Numer. Math. 1, 1959, https://doi.org/10.1007/BF01386390).
// Stops once every `needed` node is settled; a negative reduced weight or overflow declines the search.
@Suppress("LongParameterList", "ReturnCount")
internal fun differenceShortestPaths(
    edges: DifferencePathEdges,
    active: BooleanArray,
    potential: LongArray,
    origin: Int,
    needed: IntIndexedCollection,
    scratch: DifferencePathScratch,
    stop: ExecutionControl = ExecutionControl.Never,
    skipped: BooleanArray? = null,
): DifferencePathCompletion {
    val accounting = stop.accounting
    val pending = scratch.begin(origin, needed, stop)
    return scratch.settleEndpoints(pending, scratch.heap, stop, { scratch.heap.pop(stop) }) { source ->
        for (visit in edges.adjacencyStart[source] until edges.adjacencyStart[source + 1]) {
            accounting?.charge(1)
            if (stop()) return DifferencePathCompletion.Abandoned.also { scratch.completion = it }
            val edge = edges.adjacencyEdge[visit]
            if (!active[edge] || skipped?.get(edge) == true) continue
            if (edges.weight[edge] == Long.MIN_VALUE) return DifferencePathCompletion.Declined
            val target = edges.target[edge]
            if (scratch.settled(target)) continue
            val first = addExactOrNull(potential[source], edges.weight[edge])
                ?: return DifferencePathCompletion.Declined
            val reduced = subExactOrNull(first, potential[target])
                ?: return DifferencePathCompletion.Declined
            if (reduced < 0L) return DifferencePathCompletion.Declined
            val candidate = addExactOrNull(scratch.distance[source], reduced)
                ?: return DifferencePathCompletion.Declined
            if (scratch.reached(target) && candidate >= scratch.distance[target]) continue
            scratch.reach(target)
            scratch.distance[target] = candidate
            scratch.predecessor[target] = edge
            scratch.heap.push(target, candidate, stop)
        }
    }
}

// Indexed binary min-heap of nodes with in-place `decrease-key`, so a node is queued once. Subclasses own the keys
// and pass their order as `precedes`, which compares two nodes.
internal open class DifferenceNodeHeap(capacity: Int) {
    @JvmField protected val heap = IntArray(capacity)

    @JvmField protected val pos = IntArray(capacity) { -1 }

    @JvmField protected var size = 0

    fun isEmpty(): Boolean = size == 0

    fun clear(stop: ExecutionControl) {
        stop.charge(size.toLong())
        for (i in 0 until size) pos[heap[i]] = -1
        size = 0
    }

    // Restores the order after the key of `id` was set or lowered, queueing `id` when it is absent.
    protected inline fun place(id: Int, stop: ExecutionControl, precedes: (Int, Int) -> Boolean) {
        val accounting = if (stop === ExecutionControl.Never) null else stop.accounting
        if (pos[id] < 0) {
            heap[size] = id
            pos[id] = size
            size++
        }
        siftHeapUp(pos[id], { a, b -> precedes(heap[a], heap[b]) }, { a, b -> swap(a, b) }) { accounting?.charge(1) }
    }

    protected inline fun take(stop: ExecutionControl, precedes: (Int, Int) -> Boolean): Int {
        val top = heap[0]
        pos[top] = -1
        size--
        if (size > 0) {
            heap[0] = heap[size]
            pos[heap[0]] = 0
            val accounting = if (stop === ExecutionControl.Never) null else stop.accounting
            siftHeapDown(0, size, { a, b -> precedes(heap[a], heap[b]) }, { a, b -> swap(a, b) }) {
                accounting?.charge(1)
            }
        }
        return top
    }

    protected fun swap(a: Int, b: Int) {
        val x = heap[a]
        val y = heap[b]
        heap[a] = y
        heap[b] = x
        pos[y] = a
        pos[x] = b
    }
}

internal class DifferenceLongHeap(capacity: Int) : DifferenceNodeHeap(capacity) {
    private val keys = LongArray(capacity)

    fun push(id: Int, key: Long, stop: ExecutionControl) {
        if (pos[id] >= 0 && key >= keys[id]) return
        keys[id] = key
        place(id, stop) { a, b -> keys[a] < keys[b] }
    }

    fun pop(stop: ExecutionControl): Int = take(stop) { a, b -> keys[a] < keys[b] }
}
