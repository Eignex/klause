package com.eignex.klause.theory.qflra

import com.eignex.klause.arithmetic.difference.DifferenceEdge
import com.eignex.klause.arithmetic.difference.DifferenceFragment
import com.eignex.klause.arithmetic.difference.ShortestPaths
import com.eignex.klause.solver.search.ComponentResult
import com.eignex.klause.solver.search.SearchContext
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.util.ExecutionControl

private const val ROOT_PATH_WORK_LIMIT = 65_536L

internal fun publishIntegerDifferenceRootBounds(
    source: DifferenceFragment,
    numIntVars: Int,
    finite: IntArray,
    context: SearchContext,
    stop: ExecutionControl,
): ComponentResult {
    if (finite.isEmpty() || context.decisionLevel != 0) {
        return ComponentResult.Consistent
    }
    val edges = ArrayList<DifferenceEdge>()
    val connected = BooleanArray(numIntVars)
    for (edge in source.edges) {
        if (edge.guard != DifferenceEdge.ALWAYS) continue
        edges += edge
        if (!edge.domainBound) {
            if (edge.source >= 0) connected[edge.source] = true
            if (edge.target >= 0) connected[edge.target] = true
        }
    }
    if (finite.none { connected[it] }) return ComponentResult.Consistent
    // Root publications are fixed for the invocation, so these paths need no Boolean premises.
    for (variable in source.nodes) {
        context.intUpperBound(variable)?.let { edges += DifferenceEdge(DifferenceFragment.ZERO, variable, it) }
        context.intLowerBound(variable)?.takeUnless { it == Long.MIN_VALUE }?.let {
            edges += DifferenceEdge(variable, DifferenceFragment.ZERO, -it)
        }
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
    for (variable in finite) {
        if (!connected[variable]) continue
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

private fun DifferenceFragment.rootPaths(stop: ExecutionControl): Pair<ShortestPaths, ShortestPaths>? {
    val construction = edges.size * 4L
    val workPerNode = 4L + edges.size * 2L
    if (numNodes > (ROOT_PATH_WORK_LIMIT - construction) / workPerNode) return null
    val maximum = (construction + numNodes * workPerNode).toInt()
    val work = stop.admission?.takeIf { it.metered }
    val reservation = work?.reserve(maximum)
    if (work != null && (reservation == null || reservation.capacity < maximum)) {
        reservation?.settle(0)
        return null
    }
    var used = 0
    val charge: (Long) -> Unit = if (reservation == null) stop::charge else { used += it.toInt() }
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
