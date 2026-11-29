package com.eignex.klause.localsearch.tour

import com.eignex.klause.factor.circuit.SuccessorRelocation
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.propagation.Assumptions
import com.eignex.klause.util.ExecutionControl
import kotlin.random.Random

internal class AnchoredTourSearch(
    private val tour: AnchoredTour,
    domains: Array<IntDomain>,
    assumptions: Assumptions,
) {
    private val completion = tour.completion(domains, assumptions)

    fun improve(
        seed: Long,
        stop: ExecutionControl,
        offer: (Assumptions) -> Boolean,
    ) {
        val routes = completion ?: return
        val random = Random(seed)
        var best: Long? = null
        fun offerTour(candidate: ScheduledTour) {
            if (stop() || best?.let { candidate.returnTime >= it } == true) return
            val pins = routes.pins(candidate, stop) ?: return
            if (offer(pins)) best = candidate.returnTime
        }

        for (restart in 0..tour.size) {
            if (stop()) return
            val order = routes.seedOrder(restart != 0, random.takeIf { restart > 1 }, stop) ?: continue
            improveRoute(order, routes, stop, ::offerTour)
        }
    }

    private fun improveRoute(
        order: IntArray,
        routes: AnchoredTour.Completion,
        stop: ExecutionControl,
        offer: (ScheduledTour) -> Unit,
    ) {
        var current = routes.schedule(order, stop)
        current?.let(offer)
        var route = order
        while (!stop()) {
            var best = current
            val successors = IntArray(order.size)
            for (index in 0 until route.lastIndex) successors[route[index]] = route[index + 1]
            for (from in 1 until order.lastIndex) {
                for (insertion in 0 until order.lastIndex) {
                    stop.charge(1)
                    if (stop()) return
                    val move = SuccessorRelocation.inCycle(successors, route[from], route[from - 1], route[insertion])
                        ?: continue
                    val moved = successors.copyOf().also(move::applyTo)
                    val relocated = IntArray(order.size)
                    for (rank in 1..order.lastIndex) relocated[rank] = moved[relocated[rank - 1]]
                    val candidate = routes.schedule(relocated, stop) ?: continue
                    if (best == null || candidate.returnTime < best.returnTime) {
                        best = candidate
                        offer(candidate)
                    }
                }
            }
            if (best == null || best === current) return
            current = best
            route = best.order
        }
    }
}

internal class ScheduledTour(val order: IntArray, val starts: LongArray) {
    val returnTime: Long get() = starts.last()
}
