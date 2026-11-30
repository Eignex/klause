package com.eignex.klause.arithmetic.difference

import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import com.eignex.util.collections.IntArrayList
import com.eignex.util.numbers.addExactOrNull
import com.eignex.util.numbers.subExactOrNull

internal enum class DifferencePathCompletion { Completed, Abandoned, Declined }

internal class DifferencePathEdges(
    val source: IntArray,
    val target: IntArray,
    val weight: LongArray,
    val adjacencyStart: IntArray,
    val adjacencyEdge: IntArray,
)

internal class DifferencePathScratch(size: Int) {
    val distance = LongArray(size)
    val predecessor = IntArray(size)
    private val reached = IntArray(size)
    private val settled = IntArray(size)
    private val needed = IntArray(size)
    val heap = DifferenceLongHeap(size)
    var origin = -1
        private set
    var completion = DifferencePathCompletion.Declined
    private var stamp = 0

    private fun reset(source: Int, stop: ExecutionControl) {
        completion = DifferencePathCompletion.Declined
        if (stamp == Int.MAX_VALUE) {
            stop.accounting?.charge(reached.size * 3L)
            reached.fill(0)
            settled.fill(0)
            needed.fill(0)
            stamp = 0
        }
        stamp++
        origin = source
    }

    private fun need(node: Int): Boolean {
        if (needed[node] == stamp) return false
        needed[node] = stamp
        return true
    }

    private fun pushOrigin(source: Int, stop: ExecutionControl) {
        distance[source] = 0L
        predecessor[source] = -1
        reached[source] = stamp
        heap.push(source, 0L, stop)
    }

    fun begin(source: Int, endpoints: IntArray, stop: ExecutionControl): Int {
        reset(source, stop)
        val accounting = stop.accounting
        var pending = 0
        for (node in endpoints) {
            accounting?.charge(1)
            if (need(node)) pending++
        }
        heap.clear(stop)
        pushOrigin(source, stop)
        return pending
    }

    suspend fun SequenceScope<Unit>.beginPreparation(
        source: Int,
        endpoints: IntArray,
        batchSize: Int,
    ): Int {
        reset(source, ExecutionControl.Never)
        var pending = 0
        for ((index, node) in endpoints.withIndex()) {
            if (need(node)) pending++
            if ((index + 1) % batchSize == 0) yield(Unit)
        }
        yieldAll(heap.clearPreparation(batchSize))
        pushOrigin(source, ExecutionControl.Never)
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
        val accounting =
            stop.accounting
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

// Dijkstra shortest paths from [origin] over reduced weights `w(e) + potential(u) - potential(v)`, which
// are non-negative under a feasible [potential] (D. B. Johnson, "Efficient algorithms for shortest paths in
// sparse networks", J. ACM 24(1), 1977, https://doi.org/10.1145/321992.321993; E. W. Dijkstra, "A note on
// two problems in connexion with graphs", Numer. Math. 1, 1959, https://doi.org/10.1007/BF01386390).
// Stops once every [needed] node is settled; a negative reduced weight or overflow declines the search.
@Suppress("LongParameterList", "ReturnCount")
internal fun differenceShortestPaths(
    edges: DifferencePathEdges,
    active: BooleanArray,
    potential: LongArray,
    origin: Int,
    needed: IntArray,
    scratch: DifferencePathScratch,
    stop: ExecutionControl = ExecutionControl.Never,
    skipped: BooleanArray? = null,
): DifferencePathCompletion {
    val accounting = stop.accounting
    var pending = scratch.begin(origin, needed, stop)
    while (!scratch.heap.isEmpty() && pending > 0) {
        if (stop()) return DifferencePathCompletion.Abandoned.also { scratch.completion = it }
        accounting?.charge(1)
        val source = scratch.heap.pop(stop)
        if (scratch.settle(source)) pending--
        for (visit in edges.adjacencyStart[source] until edges.adjacencyStart[source + 1]) {
            accounting?.charge(1)
            if (stop()) return DifferencePathCompletion.Abandoned.also { scratch.completion = it }
            val edge = edges.adjacencyEdge[visit]
            if (!active[edge] || skipped?.get(edge) == true) continue
            if (!relaxPath(edges, potential, source, edge, scratch, stop, reversePotential = false)) {
                return DifferencePathCompletion.Declined
            }
        }
    }
    val result = if (stop()) DifferencePathCompletion.Abandoned else DifferencePathCompletion.Completed
    scratch.completion = result
    return result
}

@Suppress("LongParameterList")
internal fun differenceShortestPathPreparation(
    edges: DifferencePathEdges,
    potential: LongArray,
    origin: Int,
    needed: IntArray,
    scratch: DifferencePathScratch,
    reversePotential: Boolean,
    batchSize: Int,
): Sequence<Unit> = sequence {
    val stop = ExecutionControl.Never
    var pending = with(scratch) { this@sequence.beginPreparation(origin, needed, batchSize) }
    var remaining = batchSize
    while (!scratch.heap.isEmpty() && pending > 0) {
        val source = scratch.heap.pop(stop)
        if (scratch.settle(source)) pending--
        for (visit in edges.adjacencyStart[source] until edges.adjacencyStart[source + 1]) {
            if (--remaining == 0) {
                yield(Unit)
                remaining = batchSize
            }
            val edge = edges.adjacencyEdge[visit]
            if (!relaxPath(edges, potential, source, edge, scratch, stop, reversePotential)) return@sequence
        }
    }
    scratch.completion = DifferencePathCompletion.Completed
}

@Suppress("LongParameterList", "ReturnCount")
private fun relaxPath(
    edges: DifferencePathEdges,
    potential: LongArray,
    source: Int,
    edge: Int,
    scratch: DifferencePathScratch,
    stop: ExecutionControl,
    reversePotential: Boolean,
): Boolean {
    val weight = edges.weight[edge]
    if (weight == Long.MIN_VALUE) return false
    val target = edges.target[edge]
    if (scratch.settled(target)) return true
    val first = addExactOrNull(potential[if (reversePotential) target else source], weight) ?: return false
    val reduced = subExactOrNull(first, potential[if (reversePotential) source else target]) ?: return false
    if (reduced < 0L) return false
    val candidate = addExactOrNull(scratch.distance[source], reduced) ?: return false
    if (scratch.reached(target) && candidate >= scratch.distance[target]) return true
    scratch.reach(target)
    scratch.distance[target] = candidate
    scratch.predecessor[target] = edge
    scratch.heap.push(target, candidate, stop)
    return true
}

// Indexed binary min-heap over [Long] keys; `decrease-key` in place so a vertex is queued once.
internal class DifferenceLongHeap(capacity: Int) {
    private val heap = IntArray(capacity)
    private val pos = IntArray(capacity) { -1 }
    private val keys = LongArray(capacity)
    private var size = 0

    fun isEmpty(): Boolean = size == 0

    fun clear(stop: ExecutionControl = ExecutionControl.Never) {
        stop.charge(size.toLong())
        for (i in 0 until size) pos[heap[i]] = -1
        size = 0
    }

    fun clearPreparation(batchSize: Int): Sequence<Unit> = sequence {
        for (i in 0 until size) {
            pos[heap[i]] = -1
            if ((i + 1) % batchSize == 0) yield(Unit)
        }
        size = 0
    }

    fun push(id: Int, key: Long, stop: ExecutionControl = ExecutionControl.Never) {
        val p = pos[id]
        if (p >= 0 && key >= keys[id]) return
        val accounting = if (stop === ExecutionControl.Never) null else stop.accounting
        if (p >= 0) {
            keys[id] = key
            siftUp(p, accounting)
            return
        }
        keys[id] = key
        heap[size] = id
        pos[id] = size
        size++
        siftUp(size - 1, accounting)
    }

    fun pop(stop: ExecutionControl = ExecutionControl.Never): Int {
        val top = heap[0]
        pos[top] = -1
        size--
        if (size > 0) {
            heap[0] = heap[size]
            pos[heap[0]] = 0
            siftDown(0, if ( stop === ExecutionControl.Never) null else stop.accounting)
        }
        return top
    }

    private fun siftUp(start: Int, accounting: WorkMeter?) {
        var i = start
        while (i > 0) {
            accounting?.charge(1)
            val parent = (i - 1) / 2
            if (keys[heap[parent]] <= keys[heap[i]]) break
            swap(i, parent)
            i = parent
        }
    }

    private fun siftDown(start: Int, accounting: WorkMeter?) {
        var i = start
        while (true) {
            accounting?.charge(1)
            val left = 2 * i + 1
            if (left >= size) break
            val right = left + 1
            val child = if (right < size && keys[heap[right]] < keys[heap[left]]) right else left
            if (keys[heap[i]] <= keys[heap[child]]) break
            swap(i, child)
            i = child
        }
    }

    private fun swap(a: Int, b: Int) {
        val x = heap[a]
        val y = heap[b]
        heap[a] = y
        heap[b] = x
        pos[y] = a
        pos[x] = b
    }
}
