package com.eignex.klause.factor.tree

import com.eignex.klause.InternalKlauseApi

@InternalKlauseApi
class TreeGraph(val tree: RootedTree) {
    val starts = IntArray(tree.nodes.size + 1)
    val incident = IntArray(2 * tree.edges.size)

    init {
        for (edge in tree.edges.indices) {
            starts[tree.from[edge] + 1]++
            starts[tree.to[edge] + 1]++
        }
        for (node in tree.nodes.indices) starts[node + 1] += starts[node]
        val write = starts.copyOf()
        for (edge in tree.edges.indices) {
            incident[write[tree.from[edge]]++] = edge
            incident[write[tree.to[edge]]++] = edge
        }
    }

    fun other(edge: Int, vertex: Int): Int = tree.from[edge] xor tree.to[edge] xor vertex
}

@InternalKlauseApi
class TreeComponents(size: Int) {
    private val parent = IntArray(size)

    fun reset() = parent.fill(-1)

    fun connected(a: Int, b: Int): Boolean = leader(a) == leader(b)

    fun join(a: Int, b: Int): Boolean {
        var u = leader(a)
        var v = leader(b)
        if (u == v) return false
        if (parent[u] > parent[v]) {
            val swap = u
            u = v
            v = swap
        }
        parent[u] += parent[v]
        parent[v] = u
        return true
    }

    private fun leader(node: Int): Int {
        var at = node
        while (parent[at] >= 0) {
            val next = parent[at]
            if (parent[next] >= 0) parent[at] = parent[next]
            at = next
        }
        return at
    }
}
