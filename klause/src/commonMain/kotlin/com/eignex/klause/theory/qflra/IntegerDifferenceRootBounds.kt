package com.eignex.klause.theory.qflra

import com.eignex.klause.arithmetic.difference.DifferenceEdge
import com.eignex.klause.arithmetic.difference.DifferenceFragment
import com.eignex.klause.arithmetic.difference.ShortestPaths
import com.eignex.klause.ir.IntBounds
import com.eignex.klause.solver.search.ComponentResult
import com.eignex.klause.solver.search.SearchContext
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet

private const val ROOT_PATH_WORK_LIMIT = 65_536L

internal fun publishIntegerDifferenceRootBounds(
    source: DifferenceFragment,
    declared: IntBounds,
    finite: IntArray,
    context: SearchContext,
    stop: ExecutionControl,
): ComponentResult {
    if (finite.isEmpty() || context.decisionLevel != 0) {
        return ComponentResult.Consistent
    }
    val edges = ArrayList<DifferenceEdge>()
    val connected = IntHashSet()
    for (edge in source.edges) {
        stop.charge(1)
        if (stop()) return ComponentResult.Indeterminate
        if (edge.guard != DifferenceEdge.ALWAYS || edge.domainBound) continue
        edges += edge
        if (edge.source >= 0) connected.add(edge.source)
        if (edge.target >= 0) connected.add(edge.target)
        if (rootWorkLimit(edges.size, connected.size + 1) == null) return ComponentResult.Consistent
    }
    val peers = IntArrayList()
    for (variable in finite) {
        stop.charge(1)
        if (stop()) return ComponentResult.Indeterminate
        if (variable in connected) peers.add(variable)
    }
    if (peers.isEmpty()) return ComponentResult.Consistent
    // Root publications are fixed for the invocation, so these paths need no Boolean premises.
    for (variable in connected.toIntArray().sortedArray()) {
        stop.charge(2)
        if (stop()) return ComponentResult.Indeterminate
        val declaredUpper = if (declared.hasUpper(variable)) declared.upper(variable) else null
        val declaredLower = if (declared.hasLower(variable)) declared.lower(variable) else null
        val upper = context.intUpperBound(variable)?.let { minOf(it, declaredUpper ?: it) } ?: declaredUpper
        val lower = context.intLowerBound(variable)?.let { maxOf(it, declaredLower ?: it) } ?: declaredLower
        upper?.let { edges += DifferenceEdge(DifferenceFragment.ZERO, variable, it) }
        lower?.takeUnless { it == Long.MIN_VALUE }?.let {
            edges += DifferenceEdge(variable, DifferenceFragment.ZERO, -it)
        }
        if (rootWorkLimit(edges.size, connected.size + 1) == null) return ComponentResult.Consistent
    }
    val fragment = DifferenceFragment(edges)
    if (!fragment.carriesAPotential()) return ComponentResult.Consistent
    val (upper, negatedLower) = fragment.rootPaths(stop)
        ?: return if (stop()) ComponentResult.Indeterminate else ComponentResult.Consistent
    if (stop()) return ComponentResult.Indeterminate
    if (upper == ShortestPaths.Infeasible || negatedLower == ShortestPaths.Infeasible) {
        return ComponentResult.Conflict()
    }
    if (upper !is ShortestPaths.Found || negatedLower !is ShortestPaths.Found) return ComponentResult.Consistent
    for (index in 0 until peers.size) {
        stop.charge(1)
        if (stop()) return ComponentResult.Indeterminate
        val variable = peers[index]
        val node = fragment.nodeOf(variable)
        val lower = negatedLower.values[node].takeIf { negatedLower.reachable[node] }?.let { -it }
        val newUpper = upper.values[node].takeIf { upper.reachable[node] }
        if (lower != null && newUpper != null && lower > newUpper) return ComponentResult.Conflict()
        if (stop()) return ComponentResult.Indeterminate
        if (lower != null && lower > (context.intLowerBound(variable) ?: Long.MIN_VALUE)) {
            val result = context.publish(SearchDecision.IntAtLeast(variable, lower))
            if (result !is ComponentResult.Consistent) return result
        }
        if (newUpper != null && newUpper < (context.intUpperBound(variable) ?: Long.MAX_VALUE)) {
            val result = context.publish(SearchDecision.IntAtMost(variable, newUpper))
            if (result !is ComponentResult.Consistent) return result
        }
    }
    return ComponentResult.Consistent
}

private fun rootWorkLimit(edges: Int, nodes: Int): Int? {
    val construction = edges * 4L
    val workPerNode = 4L + edges * 2L
    if (nodes > (ROOT_PATH_WORK_LIMIT - construction) / workPerNode) return null
    return (construction + nodes * workPerNode).toInt()
}

private fun DifferenceFragment.rootPaths(stop: ExecutionControl): Pair<ShortestPaths, ShortestPaths>? {
    val construction = edges.size * 4L
    val maximum = rootWorkLimit(edges.size, numNodes) ?: return null
    val work = stop.admission?.takeIf { it.metered }
    val reservation = work?.reserve(maximum)
    if (work != null && (reservation == null || reservation.capacity < maximum)) {
        reservation?.settle(0)
        return null
    }
    var used = 0
    val charge: (Long) -> Unit = { units ->
        if (reservation == null) stop.charge(units) else used += units.toInt()
    }
    return try {
        if (stop()) return null
        val graph = graph()
        charge(construction)
        val upper = graph.shortestPaths(zeroNode, cancelled = stop::isCancelled, onWork = charge)
        if (stop()) return null
        val negatedLower = graph.shortestPaths(zeroNode, reversed = true, cancelled = stop::isCancelled,
            onWork = charge)
        upper to negatedLower
    } finally {
        reservation?.settle(used)
    }
}
