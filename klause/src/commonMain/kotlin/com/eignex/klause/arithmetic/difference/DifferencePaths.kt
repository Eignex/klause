package com.eignex.klause.arithmetic.difference

import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.GenerationMarks
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntIndexedCollection
import com.eignex.util.collections.siftHeapDown
import com.eignex.util.collections.siftHeapUp
import com.eignex.util.numbers.BigFraction

internal enum class DifferencePathCompletion { Completed, Abandoned, Declined }

// One shortest-path query: node marks, the predecessor tree, distances `(value, eps)` valued in the
// representation of the lane that runs it, and the binary min-heap of reached nodes they order.
internal class DifferencePathScratch(size: Int) {
    val predecessor = IntArray(size)
    val longDistance = LongArray(size)
    val exactDistance = Array(size) { BigFraction.ZERO }
    val distanceEps = LongArray(size)
    private val reached = GenerationMarks(size)
    private val settled = GenerationMarks(size)
    private val needed = GenerationMarks(size)
    private val heap = IntArray(size)
    private val position = IntArray(size) { -1 }
    private var queued = 0
    private var pending = 0
    private var exact = false
    internal var bounded = true
    internal var longLimit = 0L
    internal var exactLimit = BigFraction.ZERO
    internal var limitEps = 0L
    internal var activeNode = -1
    internal var activeEdge = -1
    var origin = -1
        private set
    var completion = DifferencePathCompletion.Declined

    // Prepares a query from `source` whose endpoints are added incrementally before `startSearch`.
    fun prepare(source: Int, exact: Boolean) {
        completion = DifferencePathCompletion.Declined
        reached.clear()
        settled.clear()
        needed.clear()
        origin = source
        pending = 0
        queued = 0
        this.exact = exact
        bounded = true
        longLimit = 0L
        exactLimit = BigFraction.ZERO
        limitEps = 0L
        activeNode = -1
        activeEdge = -1
    }

    fun addEndpoint(node: Int) {
        if (needed.add(node)) pending++
    }

    fun startSearch(stop: ExecutionControl) {
        if (pending == 0) pending = 1
        longDistance[origin] = 0L
        exactDistance[origin] = BigFraction.ZERO
        distanceEps[origin] = 0L
        reach(origin, -1, stop)
    }

    // Starts a query from `source` that is over once all `endpoints` are settled, or without any, once no reached node
    // is left.
    fun begin(source: Int, endpoints: IntIndexedCollection, exact: Boolean, stop: ExecutionControl) {
        prepare(source, exact)
        val accounting = stop.accounting
        for (i in 0 until endpoints.size) {
            accounting?.charge(1)
            addEndpoint(endpoints[i])
        }
        startSearch(stop)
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
        settled.add(node)
        if (node in needed) pending--
        return node
    }

    fun settled(node: Int): Boolean = node in settled
    fun reached(node: Int): Boolean = node in reached

    // Queues `node`, whose distance was set or lowered through `edge`.
    fun reach(node: Int, edge: Int, stop: ExecutionControl) {
        predecessor[node] = edge
        if (reached.add(node)) {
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
        if (stop()) return null
        val accounting = stop.accounting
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
