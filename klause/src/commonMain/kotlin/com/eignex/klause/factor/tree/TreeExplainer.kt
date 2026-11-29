package com.eignex.klause.factor.tree

import com.eignex.klause.ir.Lit
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.boolPinnedAt
import com.eignex.klause.propagation.checkFiniteWork
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet

internal class TreeExplainer(private val graph: TreeGraph) {
    private val tree = graph.tree
    private val queue = IntArray(tree.nodes.size)
    private val reached = BooleanArray(tree.nodes.size)
    private val parentEdge = IntArray(tree.nodes.size)
    private var size = 0

    fun cut(
        state: PropagationState,
        atTrail: Int,
        anchor: Int,
        terminal: Int,
        skipEdge: Int = -1,
        skipNode: Int = -1,
    ): IntArray {
        walk(state, terminal) { edge, next ->
            edge != skipEdge && next != skipNode && blockedAt(state, edge, next, atTrail) == Lit.NONE
        }
        check(!reached[anchor]) { "tree cut still reaches both terminals" }
        val reason = TreeReason()
        reason.add(Lit.negate(tree.nodes[anchor])).add(Lit.negate(tree.nodes[terminal]))
        for (i in 0 until size) {
            val node = queue[i]
            for (arc in graph.starts[node] until graph.starts[node + 1]) {
                state.checkFiniteWork()
                val edge = graph.incident[arc]
                val next = graph.other(edge, node)
                if (edge != skipEdge && next != skipNode && !reached[next]) {
                    reason.add(blockedAt(state, edge, next, atTrail))
                }
            }
        }
        return reason.toArray()
    }

    fun cycle(state: PropagationState, atTrail: Int, closingEdge: Int): IntArray {
        val from = tree.from[closingEdge]
        var node = tree.to[closingEdge]
        walk(state, from, goal = node) { edge, _ ->
            edge != closingEdge && state.holdsAt(tree.edges[edge], atTrail)
        }
        check(reached[node]) { "tree cycle has no selected closing path" }
        val reason = TreeReason()
        while (node != from) {
            state.checkFiniteWork()
            val edge = parentEdge[node]
            reason.add(Lit.negate(tree.edges[edge]))
            node = graph.other(edge, node)
        }
        return reason.toArray()
    }

    private fun blockedAt(state: PropagationState, edge: Int, node: Int, atTrail: Int): Int {
        val present = tree.nodes[node]
        val selected = tree.edges[edge]
        return when {
            state.holdsAt(Lit.negate(present), atTrail) -> present
            state.holdsAt(Lit.negate(selected), atTrail) -> selected
            else -> Lit.NONE
        }
    }

    private fun PropagationState.holdsAt(literal: Int, atTrail: Int): Boolean {
        val variable = Lit.variable(literal)
        return boolPinnedAt(variable, atTrail) && Lit.evaluate(literal, boolValueAt(variable))
    }

    private inline fun walk(state: PropagationState, start: Int, goal: Int = -1, open: (Int, Int) -> Boolean) {
        reached.fill(false)
        queue[0] = start
        reached[start] = true
        size = 1
        var head = 0
        while (head < size) {
            state.checkFiniteWork()
            val node = queue[head++]
            if (node == goal) return
            for (arc in graph.starts[node] until graph.starts[node + 1]) {
                state.checkFiniteWork()
                val edge = graph.incident[arc]
                val next = graph.other(edge, node)
                if (reached[next] || !open(edge, next)) continue
                reached[next] = true
                parentEdge[next] = edge
                queue[size++] = next
            }
        }
    }
}

internal class TreeReason {
    private val seen = IntHashSet()
    private val literals = IntArrayList()

    fun add(literal: Int): TreeReason {
        if (literal != Lit.NONE && seen.add(literal)) literals.add(literal)
        return this
    }

    fun toArray(): IntArray = literals.toIntArray()
}
