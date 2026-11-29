package com.eignex.klause.localsearch.tour

import com.eignex.klause.ir.IntDomain
import com.eignex.klause.propagation.Assumptions
import com.eignex.klause.util.ExecutionControl
import kotlin.random.Random

internal class AnchoredTour(
    private val successor: IntArray,
    private val predecessor: IntArray,
    private val position: IntArray,
    private val atPosition: IntArray,
    private val times: IntArray,
    private val vertexOffset: Int,
    private val positionOffset: Int,
    private val timing: TourTiming,
) {
    val size: Int get() = times.size

    fun pins(
        order: IntArray,
        domains: Array<IntDomain>,
        assumptions: Assumptions,
        stop: ExecutionControl,
    ): Assumptions? {
        val routes = completion(domains, assumptions) ?: return null
        val scheduled = routes.schedule(order, stop) ?: return null
        return routes.pins(scheduled, stop)
    }

    fun completion(domains: Array<IntDomain>, assumptions: Assumptions): Completion? {
        val timeDomains = Array(size) { vertex ->
            val column = times[vertex]
            val domain = domains[column]
            val pin = assumptions.intValueOrNull(column)
            if (pin == null) domain else {
                if (pin !in domain) return null
                IntDomain(pin, pin)
            }
        }
        return Completion(domains, timeDomains, assumptions)
    }

    inner class Completion internal constructor(
        private val domains: Array<IntDomain>,
        private val timeDomains: Array<IntDomain>,
        private val assumptions: Assumptions,
    ) {
        fun schedule(order: IntArray, stop: ExecutionControl): ScheduledTour? {
            val starts = timing.complete(order, timeDomains, stop) ?: return null
            for (rank in order.indices) {
                stop.charge(1)
                if (stop()) return null
                val vertex = order[rank]
                val next = order[(rank + 1) % size]
                if (!allowsPosition(vertex, rank) || !allowsEdge(vertex, next)) return null
            }
            return ScheduledTour(order, starts)
        }

        fun pins(tour: ScheduledTour, stop: ExecutionControl): Assumptions? {
            var result = assumptions
            fun pin(id: Int, value: Long): Boolean {
                val previous = result.intValueOrNull(id)
                if (previous != null) return previous == value
                result = result.withInt(id, value)
                return true
            }
            val order = tour.order
            for (rank in order.indices) {
                if (stop()) return null
                val vertex = order[rank]
                val next = order[(rank + 1) % size]
                if (!pin(successor[vertex], vertexValue(next)) ||
                    !pin(predecessor[next], vertexValue(vertex)) ||
                    !pin(position[vertex], positionOffset.toLong() + rank) ||
                    !pin(atPosition[rank], vertexValue(vertex)) ||
                    !pin(times[vertex], tour.starts[vertex])
                ) return null
            }
            return result
        }

        fun seedOrder(timed: Boolean, random: Random?, stop: ExecutionControl): IntArray? {
            val order = IntArray(size)
            val selected = BooleanArray(size)
            val candidates = IntArray(if (random == null) 1 else 3)
            val scores = LongArray(candidates.size)
            var arrival = 0L
            for (rank in 1 until order.lastIndex) {
                val from = order[rank - 1]
                var count = 0
                for (vertex in 1 until order.lastIndex) {
                    stop.charge(1)
                    if (stop()) return null
                    if (selected[vertex] || !allowsPosition(vertex, rank) || !allowsEdge(from, vertex) ||
                        (rank == order.lastIndex - 1 && !allowsEdge(vertex, order.lastIndex))
                    ) continue
                    val score = if (timed) {
                        timing.arrival(from, vertex, arrival, timeDomains[from], stop) ?: continue
                    } else timing.firstBucketTravel(from, vertex)
                    var insertion = count
                    while (insertion > 0 && score < scores[insertion - 1]) insertion--
                    if (insertion == candidates.size) continue
                    count = minOf(count + 1, candidates.size)
                    for (slot in count - 1 downTo insertion + 1) {
                        candidates[slot] = candidates[slot - 1]
                        scores[slot] = scores[slot - 1]
                    }
                    candidates[insertion] = vertex
                    scores[insertion] = score
                }
                if (count == 0) return null
                val choice = random?.nextInt(count) ?: 0
                val vertex = candidates[choice]
                order[rank] = vertex
                selected[vertex] = true
                if (timed) arrival = scores[choice]
            }
            order[order.lastIndex] = order.lastIndex
            return order
        }

        private fun allowsPosition(vertex: Int, rank: Int): Boolean =
            allows(position[vertex], positionOffset.toLong() + rank) && allows(atPosition[rank], vertexValue(vertex))

        private fun allowsEdge(from: Int, to: Int): Boolean =
            allows(successor[from], vertexValue(to)) && allows(predecessor[to], vertexValue(from))

        private fun allows(column: Int, value: Long): Boolean = value in domains[column] &&
            (assumptions.intValueOrNull(column)?.let { it == value } ?: true)

        private fun vertexValue(vertex: Int): Long = vertexOffset.toLong() + vertex
    }
}
