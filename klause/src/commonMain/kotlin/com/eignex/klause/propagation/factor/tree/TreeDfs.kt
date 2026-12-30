package com.eignex.klause.propagation.factor.tree

import com.eignex.klause.factor.tree.TreeGraph
import com.eignex.klause.propagation.PropagationState

internal class TreeDfs(private val graph: TreeGraph) {
    val entry = IntArray(graph.tree.nodes.size)
    val low = IntArray(entry.size)
    val order = IntArray(entry.size)
    val parentEdge = IntArray(entry.size)
    private val nextArc = IntArray(entry.size)
    var visited = 0
        private set

    fun reset() {
        entry.fill(-1)
        visited = 0
    }

    inline fun walk(
        state: PropagationState,
        start: Int,
        available: (Int, Int) -> Boolean,
        discover: (Int) -> Unit,
        finish: (Int, Int) -> Boolean,
    ): Boolean {
        var node = start
        enter(node, -1)
        discover(node)
        while (true) {
            state.checkFiniteWork()
            val parent = parentEdge[node]
            if (nextArc[node] == graph.starts[node + 1]) {
                if (parent < 0) return true
                val child = node
                node = graph.other(parent, child)
                low[node] = minOf(low[node], low[child])
                if (!finish(child, node)) return false
                continue
            }
            val edge = graph.incident[nextArc[node]++]
            if (edge == parent) continue
            val other = graph.other(edge, node)
            if (!available(edge, other)) continue
            if (entry[other] < 0) {
                enter(other, edge)
                discover(other)
                node = other
            } else {
                low[node] = minOf(low[node], entry[other])
            }
        }
    }

    private fun enter(node: Int, edge: Int) {
        order[visited] = node
        entry[node] = visited
        low[node] = visited++
        parentEdge[node] = edge
        nextArc[node] = graph.starts[node]
    }
}
