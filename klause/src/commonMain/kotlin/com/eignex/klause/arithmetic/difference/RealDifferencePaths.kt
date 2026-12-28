package com.eignex.klause.arithmetic.difference

import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.IntIndexedCollection
import com.eignex.util.numbers.BigFraction

// Distances `(value, eps)` of one shortest-path query, valued in the representation of the lane that runs it, and the
// queue they order.
internal class RealDifferencePathScratch(size: Int) : DifferencePathTree(size) {
    val longDistance = LongArray(size)
    val exactDistance = Array(size) { BigFraction.ZERO }
    val distanceEps = LongArray(size)
    val queue = Queue(size)
    private var exact = false

    fun begin(source: Int, endpoints: IntIndexedCollection, exact: Boolean, stop: ExecutionControl): Int {
        val pending = plant(source, endpoints, stop)
        queue.clear(stop)
        this.exact = exact
        longDistance[source] = 0L
        exactDistance[source] = BigFraction.ZERO
        distanceEps[source] = 0L
        queue.push(source, stop)
        return pending
    }

    private fun precedes(a: Int, b: Int): Boolean {
        val order = if (exact) {
            exactDistance[a].compareTo(exactDistance[b])
        } else {
            longDistance[a].compareTo(longDistance[b])
        }
        return isLess(order, distanceEps[a], distanceEps[b])
    }

    inner class Queue(capacity: Int) : DifferenceNodeHeap(capacity) {
        // The distance of `id` was set or lowered since the last call.
        fun push(id: Int, stop: ExecutionControl) = place(id, stop) { a, b -> precedes(a, b) }

        fun pop(stop: ExecutionControl): Int = take(stop) { a, b -> precedes(a, b) }
    }
}
