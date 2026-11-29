package com.eignex.klause.localsearch.tour

import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.ceilingOrNull
import com.eignex.klause.util.ExecutionControl

internal data class TourPrecedence(val before: Int, val after: Int)

internal class TourTiming(
    private val duration: LongArray,
    private val bucketWidth: Long,
    private val bucketCount: Int,
    private val incoming: Array<LongArray>,
    private val forbiddenStarts: Array<List<LongRange>>,
    private val precedences: List<TourPrecedence>,
) {
    val size: Int get() = duration.size

    init {
        require(bucketWidth > 0 && bucketCount > 0)
        require(size >= 2 && incoming.size == size && forbiddenStarts.size == size)
        val rowSize = size.toLong() * bucketCount
        require((1 until size).all { incoming[it].size.toLong() == rowSize })
        require(precedences.all { it.before in duration.indices && it.after in duration.indices })
    }

    // Waiting makes an earlier arrival dominate a later one, even when the travel profile drops.
    // A precedence against the route can only hold with equal starts across the intervening arcs.
    fun complete(
        order: IntArray,
        domains: Array<IntDomain>,
        stop: ExecutionControl,
    ): LongArray? {
        require(domains.size == size)
        if (order.size != size || order.first() != 0 || order.last() != size - 1) return null
        val position = IntArray(size) { -1 }
        for (index in order.indices) {
            stop.charge(1)
            if (stop()) return null
            val vertex = order[index]
            if (vertex !in position.indices || position[vertex] >= 0) return null
            position[vertex] = index
        }
        val ends = blockEnds(position, stop) ?: return null
        val starts = LongArray(size)
        var first = 0
        var arrival = 0L
        while (first < size) {
            if (stop()) return null
            val last = ends[first]
            if (last == size - 1) {
                val time = earliest(order, domains, first, last, arrival, stop) ?: return null
                for (index in first..last) starts[order[index]] = time
                return starts
            }
            val next = bestTransition(order, domains, first, last, arrival, stop) ?: return null
            for (index in first..last) starts[order[index]] = next.departure
            first = last + 1
            arrival = next.arrival
        }
        return null
    }

    private fun blockEnds(position: IntArray, stop: ExecutionControl): IntArray? {
        val ends = IntArray(size) { it }
        for ((before, after) in precedences) {
            stop.charge(1)
            if (stop()) return null
            val from = position[before]
            val to = position[after]
            if (from < to) continue
            if (duration[before] != 0L) return null
            ends[to] = maxOf(ends[to], from)
        }
        var first = 0
        while (first < size) {
            stop.charge(1)
            if (stop()) return null
            var end = ends[first]
            var index = first + 1
            while (index <= end) {
                stop.charge(1)
                if (stop()) return null
                end = maxOf(end, ends[index])
                index++
            }
            ends[first] = end
            first = end + 1
        }
        return ends
    }

    private fun bestTransition(
        order: IntArray,
        domains: Array<IntDomain>,
        first: Int,
        last: Int,
        lower: Long,
        stop: ExecutionControl,
    ): Transition? = bestTransition(order[last], order[last + 1], lower, first == 0, stop) {
        earliest(order, domains, first, last, it, stop)
    }

    fun firstBucketTravel(from: Int, to: Int): Long =
        addNonnegative(duration[from], incoming[to][from * bucketCount]) ?: Long.MAX_VALUE

    fun arrival(from: Int, to: Int, lower: Long, domain: IntDomain, stop: ExecutionControl): Long? =
        bestTransition(from, to, lower, from == 0, stop) {
            allowedAtOrAfter(from, domain, it, stop)?.takeIf { time -> from != 0 || time == 0L }
        }?.arrival

    private fun bestTransition(
        from: Int,
        to: Int,
        lower: Long,
        fixed: Boolean,
        stop: ExecutionControl,
        earliestDeparture: (Long) -> Long?,
    ): Transition? {
        var candidate = lower
        var best: Transition? = null
        while (!stop() && (best == null || candidate < best.arrival)) {
            stop.charge(1)
            val departure = earliestDeparture(candidate) ?: break
            val bucket = departure / bucketWidth
            if (bucket >= bucketCount) break
            val travel = incoming[to][from * bucketCount + bucket.toInt()]
            val serviceEnd = addNonnegative(departure, duration[from])
            val arrival = serviceEnd?.let { addNonnegative(it, travel) }
            if (arrival != null && (best == null || arrival < best.arrival)) best = Transition(departure, arrival)
            if (fixed) break
            candidate = bucketEnd(bucket) ?: break
        }
        return if (stop()) null else best
    }

    private fun earliest(
        order: IntArray,
        domains: Array<IntDomain>,
        first: Int,
        last: Int,
        lower: Long,
        stop: ExecutionControl,
    ): Long? {
        var time = lower
        while (!stop()) {
            var next = time
            for (index in first..last) {
                stop.charge(1)
                if (stop()) return null
                val vertex = order[index]
                val value = allowedAtOrAfter(vertex, domains[vertex], time, stop) ?: return null
                next = maxOf(next, value)
            }
            if (first == 0 && next != 0L) return null
            if (next != time) {
                time = next
                continue
            }
            if (first == last) return time
            val bucket = time / bucketWidth
            if (bucket >= bucketCount) return null
            if ((first until last).any { duration[order[it]] != 0L }) return null
            if ((first until last).all {
                    incoming[order[it + 1]][order[it] * bucketCount + bucket.toInt()] == 0L
                }
            ) return time
            if (first == 0) return null
            time = bucketEnd(bucket) ?: return null
        }
        return null
    }

    private fun allowedAtOrAfter(vertex: Int, domain: IntDomain, lower: Long, stop: ExecutionControl): Long? {
        var bound = lower
        while (!stop()) {
            val time = domain.ceilingOrNull(bound) ?: return null
            var next = time
            for (excluded in forbiddenStarts[vertex]) {
                stop.charge(1)
                if (stop()) return null
                if (time !in excluded) continue
                if (excluded.last == Long.MAX_VALUE) return null
                next = maxOf(next, excluded.last + 1)
            }
            if (next == time) return time
            bound = next
        }
        return null
    }

    private fun bucketEnd(bucket: Long): Long? =
        if (bucket + 1 > Long.MAX_VALUE / bucketWidth) null else (bucket + 1) * bucketWidth

    private fun addNonnegative(left: Long, right: Long): Long? =
        if (left > Long.MAX_VALUE - right) null else left + right

    private data class Transition(val departure: Long, val arrival: Long)
}
