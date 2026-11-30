package com.eignex.klause.arithmetic.difference

import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.LongArrayList

// How often a relaxation sweep looks at the budget: often enough to land inside one pass over a large
// edge set, rarely enough that the check does not show up against the relaxation itself.
private const val POLL_INTERVAL = 8192

internal sealed interface Potentials {
    class Found(val values: LongArray) : Potentials

    data object Infeasible : Potentials

    // The budget or arithmetic range prevented a completed sweep, so nothing is claimed.
    data object Abandoned : Potentials
}

internal sealed interface ShortestPaths {
    class Found(val values: LongArray, val reachable: BooleanArray) : ShortestPaths

    data object Infeasible : ShortestPaths

    data object Abandoned : ShortestPaths
}

// Difference constraints `to - from <= weight` as a weighted edge list. Cycle and potential searches are
// Bellman-Ford relaxations (R. Bellman, "On a routing problem", Quart. Appl. Math. 16(1), 1958,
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

    fun potentialPreparation(batchSize: Int): Sequence<Potentials?> = sequence {
        val values = LongArray(numVars)
        var remaining = batchSize
        repeat(numVars) {
            var changed = false
            for (edge in 0 until size) {
                if (--remaining == 0) {
                    yield(null)
                    remaining = batchSize
                }
                val prior = values[from[edge]]
                val bound = weight[edge]
                if (addOverflows(prior, bound)) {
                    yield(Potentials.Abandoned)
                    return@sequence
                }
                val next = prior + bound
                val target = to[edge]
                if (next >= values[target]) continue
                values[target] = next
                changed = true
            }
            if (!changed) {
                yield(Potentials.Found(values))
                return@sequence
            }
        }
        yield(if (numVars == 0) Potentials.Found(values) else Potentials.Infeasible)
    }

    // An edge cycle of negative total weight, or null when the search finds none or [cancelled] stops it.
    // Null reports no deduction; it does not prove consistency.
    fun negativeCycle(active: BooleanArray? = null, cancelled: () -> Boolean = { false }): IntArray? =
        negativeCycleWithPotential(active, cancelled, null)

    fun negativeCycleWithPotential(
        active: BooleanArray?,
        cancelled: () -> Boolean,
        onFeasible: ((LongArray) -> Unit)?,
    ): IntArray? {
        val n = numVars
        if (n == 0 || size == 0) return null
        // The virtual source makes every distance start finite and equal, which is exactly what a
        // zero-weight edge to each vertex would do, without materialising the edges.
        val dist = LongArray(n)
        val predEdge = IntArray(n) { -1 }
        var changed = -1
        var untilPoll = POLL_INTERVAL
        var overflow = false
        repeat(n + 1) {
            if (cancelled()) return null
            changed = -1
            for (e in 0 until size) {
                if (--untilPoll <= 0) {
                    untilPoll = POLL_INTERVAL
                    if (cancelled()) return null
                }
                if (active != null && !active[e]) continue
                val u = from[e]
                val v = to[e]
                val relaxed = dist[u] + weight[e]
                // A relaxation that overflows is not a real improvement; the guard keeps a wrapped
                // sum from inventing a cycle that the constraints do not contain.
                if (addOverflows(dist[u], weight[e])) {
                    overflow = true
                    continue
                }
                if (relaxed < dist[v]) {
                    dist[v] = relaxed
                    predEdge[v] = e
                    changed = v
                }
            }
            if (changed == -1) {
                if (onFeasible != null && !overflow && !cancelled()) onFeasible(dist)
                return null
            }
        }
        return extractCycle(changed, predEdge)
    }

    fun potentials(
        active: BooleanArray? = null,
        cancelled: () -> Boolean = { false },
        initial: LongArray? = null,
        onNegativeCycle: ((IntArray) -> Unit)? = null,
        onWork: ((Long) -> Unit)? = null,
    ): Potentials {
        require(initial == null || initial.size == numVars)
        onWork?.invoke(numVars.toLong() * 2L)
        val dist = initial?.copyOf() ?: LongArray(numVars)
        val predecessor = IntArray(numVars) { -1 }
        var untilPoll = POLL_INTERVAL
        repeat(numVars) {
            onWork?.invoke(size.toLong())
            if (cancelled()) return Potentials.Abandoned
            var changed = false
            for (e in 0 until size) {
                if (--untilPoll <= 0) {
                    untilPoll = POLL_INTERVAL
                    if (cancelled()) return Potentials.Abandoned
                }
                if (active != null && !active[e]) continue
                val u = from[e]
                val v = to[e]
                if (addOverflows(dist[u], weight[e])) return Potentials.Abandoned
                val relaxed = dist[u] + weight[e]
                if (relaxed < dist[v]) {
                    dist[v] = relaxed
                    predecessor[v] = e
                    changed = true
                }
            }
            if (!changed) return Potentials.Found(dist)
            val negative = hasNegativePredecessorCycle(predecessor, cancelled, onNegativeCycle, onWork)
                ?: return Potentials.Abandoned
            if (cancelled()) return Potentials.Abandoned
            if (negative) return Potentials.Infeasible
        }
        return Potentials.Infeasible
    }

    private fun hasNegativePredecessorCycle(
        predecessor: IntArray,
        cancelled: () -> Boolean,
        onNegativeCycle: ((IntArray) -> Unit)?,
        onWork: ((Long) -> Unit)?,
    ): Boolean? {
        // One allocation and bounded node, predecessor, cycle and explanation walks.
        onWork?.invoke(numVars.toLong() * 6L)
        if (cancelled()) return null
        val visited = IntArray(numVars) { -1 }
        var untilPoll = POLL_INTERVAL
        for (start in 0 until numVars) {
            if (--untilPoll <= 0) {
                untilPoll = POLL_INTERVAL
                if (cancelled()) return null
            }
            var vertex = start
            while (visited[vertex] == -1 && predecessor[vertex] >= 0) {
                if (--untilPoll <= 0) {
                    untilPoll = POLL_INTERVAL
                    if (cancelled()) return null
                }
                visited[vertex] = start
                vertex = from[predecessor[vertex]]
            }
            if (visited[vertex] != start) continue
            val cycleStart = vertex
            var sum = 0L
            var overflow = false
            do {
                if (--untilPoll <= 0) {
                    untilPoll = POLL_INTERVAL
                    if (cancelled()) return null
                }
                val edge = predecessor[vertex]
                if (addOverflows(sum, weight[edge])) overflow = true
                sum += weight[edge]
                vertex = from[edge]
            } while (vertex != cycleStart)
            if (!overflow && sum < 0L) {
                if (onNegativeCycle != null) {
                    // The predecessor walk already verified a simple, closed cycle with a checked negative sum.
                    val edges = IntArrayList()
                    do {
                        if (--untilPoll <= 0) {
                            untilPoll = POLL_INTERVAL
                            if (cancelled()) return null
                        }
                        val edge = predecessor[vertex]
                        edges.add(edge)
                        vertex = from[edge]
                    } while (vertex != cycleStart)
                    if (cancelled()) return null
                    onNegativeCycle(edges.toIntArray())
                }
                return true
            }
        }
        return false
    }

    // Shortest paths from [source], optionally following every edge backwards.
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
        var untilPoll = POLL_INTERVAL
        repeat(numVars) {
            if (cancelled()) return ShortestPaths.Abandoned
            var changed = false
            for (e in 0 until size) {
                if (--untilPoll <= 0) {
                    untilPoll = POLL_INTERVAL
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

    private fun extractCycle(seed: Int, predEdge: IntArray): IntArray? {
        var v = seed
        repeat(numVars) {
            val e = predEdge[v]
            if (e < 0) return null
            v = from[e]
        }
        val start = v
        val edges = IntArrayList()
        var cur = start
        do {
            val e = predEdge[cur]
            if (e < 0) return null
            edges.add(e)
            cur = from[e]
        } while (cur != start && edges.size <= size)
        return if (cur == start) edges.toIntArray() else null
    }

    private fun addOverflows(a: Long, b: Long): Boolean {
        val r = a + b
        return ((a xor r) and (b xor r)) < 0L
    }
}
