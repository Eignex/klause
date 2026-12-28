package com.eignex.klause.arithmetic.difference

import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.siftHeapDown
import com.eignex.klause.util.siftHeapUp
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntIndexedCollection
import com.eignex.util.numbers.BigFraction

internal enum class DifferencePathCompletion { Completed, Abandoned, Declined }

// One shortest-path query: stamped node marks, the predecessor tree, distances `(value, eps)` valued in the
// representation of the lane that runs it, and the binary min-heap of reached nodes they order.
internal class DifferencePathScratch(size: Int) {
    val predecessor = IntArray(size)
    val longDistance = LongArray(size)
    val exactDistance = Array(size) { BigFraction.ZERO }
    val distanceEps = LongArray(size)
    private val reached = IntArray(size)
    private val settled = IntArray(size)
    private val needed = IntArray(size)
    private val heap = IntArray(size)
    private val position = IntArray(size) { -1 }
    private var queued = 0
    private var pending = 0
    private var stamp = 0
    private var exact = false
    var origin = -1
        private set
    var completion = DifferencePathCompletion.Declined

    // Starts a query from `source` that is over once all `endpoints` are settled, or without any, once no reached node
    // is left.
    fun begin(source: Int, endpoints: IntIndexedCollection, exact: Boolean, stop: ExecutionControl) {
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
        pending = if (endpoints.isEmpty()) 1 else 0
        for (i in 0 until endpoints.size) {
            val node = endpoints[i]
            accounting?.charge(1)
            if (needed[node] == stamp) continue
            needed[node] = stamp
            pending++
        }
        accounting?.charge(queued.toLong())
        for (i in 0 until queued) position[heap[i]] = -1
        queued = 0
        this.exact = exact
        longDistance[source] = 0L
        exactDistance[source] = BigFraction.ZERO
        distanceEps[source] = 0L
        reach(source, -1, stop)
    }

    // The Dijkstra loop of a begun query: settles the nearest node and hands it to `relax` until the query is over.
    inline fun settle(stop: ExecutionControl, relax: (Int) -> Unit): DifferencePathCompletion {
        val accounting = stop.accounting
        while (isOpen()) {
            if (stop()) return DifferencePathCompletion.Abandoned.also { completion = it }
            accounting?.charge(1)
            relax(settleNearest(stop))
        }
        return (if (stop()) DifferencePathCompletion.Abandoned else DifferencePathCompletion.Completed)
            .also { completion = it }
    }

    fun isOpen(): Boolean = queued > 0 && pending > 0

    fun settleNearest(stop: ExecutionControl): Int {
        val node = heap[0]
        position[node] = -1
        queued--
        if (queued > 0) {
            heap[0] = heap[queued]
            position[heap[0]] = 0
            val accounting = stop.accounting
            siftHeapDown(0, queued, { a, b -> precedes(heap[a], heap[b]) }, { a, b -> swap(a, b) }) {
                accounting?.charge(1)
            }
        }
        settled[node] = stamp
        if (needed[node] == stamp) pending--
        return node
    }

    fun settled(node: Int): Boolean = settled[node] == stamp
    fun reached(node: Int): Boolean = reached[node] == stamp

    // Queues `node`, whose distance was set or lowered through `edge`.
    fun reach(node: Int, edge: Int, stop: ExecutionControl) {
        reached[node] = stamp
        predecessor[node] = edge
        if (position[node] < 0) {
            heap[queued] = node
            position[node] = queued
            queued++
        }
        val accounting = stop.accounting
        siftHeapUp(position[node], { a, b -> precedes(heap[a], heap[b]) }, { a, b -> swap(a, b) }) {
            accounting?.charge(1)
        }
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

    private fun precedes(a: Int, b: Int): Boolean {
        val order = if (exact) {
            exactDistance[a].compareTo(exactDistance[b])
        } else {
            longDistance[a].compareTo(longDistance[b])
        }
        return isLess(order, distanceEps[a], distanceEps[b])
    }

    private fun swap(a: Int, b: Int) {
        val x = heap[a]
        val y = heap[b]
        heap[a] = y
        heap[b] = x
        position[y] = a
        position[x] = b
    }
}
