package com.eignex.klause.factor.tree

internal class TreeGraph(val tree: RootedTree) {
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
