package com.eignex.klause.arithmetic.difference

import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.LongArrayList

internal sealed interface ShortestPaths {
    class Found(val values: LongArray, val reachable: BooleanArray) : ShortestPaths

    data object Infeasible : ShortestPaths

    data object Abandoned : ShortestPaths
}

// Difference constraints `to - from <= weight` as a weighted edge list. Path searches are Bellman-Ford
// relaxations (R. Bellman, "On a routing problem", Quart. Appl. Math. 16(1), 1958,
// https://doi.org/10.1090/qam/102435).
internal class DifferenceGraph(val numVars: Int) {
    private val from = IntArrayList()
    private val to = IntArrayList()
    private val weight = LongArrayList()

    val size: Int get() = from.size

    fun addEdge(source: Int, target: Int, bound: Long): Int {
        from.add(source)
        to.add(target)
        weight.add(bound)
        return from.size - 1
    }

    // Shortest paths from `source`, optionally following every edge backwards.
    //
    // Unreachable nodes have no distance; keeping that bit separately lets `Long.MAX_VALUE` remain a
    // representable path weight. Arithmetic overflow only drops a relaxation, which weakens a bound
    // computation without inventing one.
    fun shortestPaths(
        source: Int,
        active: BooleanArray? = null,
        reversed: Boolean = false,
        cancelled: () -> Boolean = { false },
        onWork: ((Long) -> Unit)? = null,
    ): ShortestPaths {
        require(source in 0 until numVars) { "source node $source is outside a $numVars-node graph" }
        val dist = LongArray(numVars)
        val reachable = BooleanArray(numVars)
        onWork?.invoke(numVars * 2L)
        reachable[source] = true
        var untilPoll = DIFFERENCE_RELAXATION_POLL_INTERVAL
        repeat(numVars) {
            if (cancelled()) return ShortestPaths.Abandoned
            var changed = false
            for (e in 0 until size) {
                if (--untilPoll <= 0) {
                    untilPoll = DIFFERENCE_RELAXATION_POLL_INTERVAL
                    if (cancelled()) {
                        onWork?.invoke(e.toLong())
                        return ShortestPaths.Abandoned
                    }
                }
                if (active != null && !active[e]) continue
                val u = if (reversed) to[e] else from[e]
                val v = if (reversed) from[e] else to[e]
                if (!reachable[u] || addOverflows(dist[u], weight[e])) continue
                val candidate = dist[u] + weight[e]
                if (!reachable[v] || candidate < dist[v]) {
                    dist[v] = candidate
                    reachable[v] = true
                    changed = true
                }
            }
            onWork?.invoke(size.toLong())
            if (!changed) return ShortestPaths.Found(dist, reachable)
        }
        return ShortestPaths.Infeasible
    }
}
