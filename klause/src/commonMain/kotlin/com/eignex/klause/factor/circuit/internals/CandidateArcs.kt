package com.eignex.klause.factor.circuit.internals

import com.eignex.klause.ir.values
import com.eignex.klause.propagation.PropagationState
import com.eignex.util.collections.IntArrayList

// Reachability over the arcs the successor domains still admit, with their reversal held in compressed rows.
// Self-loops are left out: one is an opt-out or a violation, never a tour edge.
internal class CandidateArcs(private val succ: IntArray) : CpGate() {
    private val n = succ.size
    private val head = IntArray(n + 1)
    private val cursor = IntArray(n)
    private var sources = IntArray(n)

    fun indexReversed(state: PropagationState) {
        head.fill(0)
        for (i in 0 until n) {
            state.intDomains[succ[i]].values.forEach { j ->
                if (j != i.toLong() && j in 0 until n) head[j.toInt() + 1]++
            }
        }
        for (u in 0 until n) head[u + 1] += head[u]
        if (sources.size < head[n]) sources = IntArray(maxOf(head[n], sources.size * 2))
        head.copyInto(cursor, 0, 0, n)
        for (i in 0 until n) {
            state.intDomains[succ[i]].values.forEach { j ->
                if (j != i.toLong() && j in 0 until n) sources[cursor[j.toInt()]++] = i
            }
        }
    }

    // The nodes root reaches (forward), or that reach it over the arcs last indexed.
    fun reached(state: PropagationState, root: Int, forward: Boolean): BooleanArray =
        reachedNodes(n, root) { u, frontier ->
            if (forward) {
                state.intDomains[succ[u]].values.forEach { t -> if (t in 0 until n) frontier.visit(t.toInt()) }
            } else {
                for (k in head[u] until head[u + 1]) frontier.visit(sources[k])
            }
        }
}

// The factor's retained arcs, or null when its gate skips the run.
internal fun PropagationState.changedArcs(factorId: Int, succ: IntArray): CandidateArcs? {
    val arcs = (refPayload[factorId] as? CandidateArcs) ?: CandidateArcs(succ).also { refPayload[factorId] = it }
    return if (cpGateShouldSkip(factorId)) null else arcs
}

internal class Frontier(n: Int) {
    val seen = BooleanArray(n)
    val pending = IntArrayList()

    fun visit(node: Int) {
        if (seen[node]) return
        seen[node] = true
        pending.add(node)
    }
}

internal inline fun reachedNodes(n: Int, root: Int, expand: (node: Int, frontier: Frontier) -> Unit): BooleanArray {
    val frontier = Frontier(n)
    frontier.visit(root)
    while (!frontier.pending.isEmpty()) {
        val last = frontier.pending.size - 1
        val node = frontier.pending[last]
        frontier.pending.truncateTo(last)
        expand(node, frontier)
    }
    return frontier.seen
}

// The nodes, in tour order, of the first cycle of fixed successors shorter than limit, or null. A node fixed to
// itself is a cycle of one only with selfLoops.
internal fun shortFixedCycle(state: PropagationState, succ: IntArray, limit: Int, selfLoops: Boolean): IntArray? {
    val n = succ.size
    val visited = BooleanArray(n)
    val posOnPath = IntArray(n) { -1 }
    val path = IntArrayList()
    for (start in 0 until n) {
        path.clear()
        var cur = start
        while (!visited[cur] && posOnPath[cur] < 0) {
            val d = state.intDomains[succ[cur]]
            if (d.min != d.max || d.min !in 0 until n || (!selfLoops && d.min == cur.toLong())) break
            posOnPath[cur] = path.size
            path.add(cur)
            cur = d.min.toInt()
        }
        val cycleStart = posOnPath[cur]
        if (cycleStart >= 0 && path.size - cycleStart < limit) {
            return IntArray(path.size - cycleStart) { path[cycleStart + it] }
        }
        for (k in 0 until path.size) {
            visited[path[k]] = true
            posOnPath[path[k]] = -1
        }
    }
    return null
}
