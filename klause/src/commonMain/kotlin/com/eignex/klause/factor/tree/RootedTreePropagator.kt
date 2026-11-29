package com.eignex.klause.factor.tree

import com.eignex.klause.ir.Lit
import com.eignex.klause.propagation.InterruptiblePropagator
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.checkFiniteWork
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet

internal class RootedTreePropagator(tree: RootedTree) : InterruptiblePropagator {
    private val graph = TreeGraph(tree)

    override fun propagate(state: PropagationState, factorId: Int): Boolean {
        state.finiteWork.begin()
        val scratch = (state.refPayload[factorId] as? TreePropagation)
            ?: TreePropagation(graph).also { state.refPayload[factorId] = it }
        val ok = scratch.propagate(state)
        if (!ok) scratch.failure?.let { state.propagatorFailures[this] = it }
        return ok
    }

    override fun interrupted(state: PropagationState, factorId: Int) = Unit

    override fun conflictReason(state: PropagationState, factorId: Int): IntArray? =
        state.propagatorFailures[this]
}

private class TreePropagation(private val graph: TreeGraph) {
    private val tree = graph.tree
    private val dfs = TreeDfs(graph)
    private val excludedNode = BooleanArray(tree.nodes.size)
    private val excludedEdge = BooleanArray(tree.edges.size)
    private val terminal = IntArray(tree.nodes.size)
    private val forestRoot = IntArray(tree.nodes.size)
    var failure: IntArray? = null
        private set

    fun propagate(state: PropagationState): Boolean {
        failure = null
        return filterEndpoints(state) && filterRoot(state) && filterConnectivity(state) && filterCycles(state)
    }

    private fun filterEndpoints(state: PropagationState): Boolean {
        for (edge in tree.edges.indices) {
            state.checkFiniteWork()
            val from = tree.from[edge]
            val to = tree.to[edge]
            val lit = tree.edges[edge]
            if (state.litFalse(lit)) continue
            if (from == to) {
                if (!pin(state, Lit.negate(lit), EMPTY)) return false
            } else if (!filterEndpoint(state, lit, tree.nodes[from]) || !filterEndpoint(state, lit, tree.nodes[to])) {
                return false
            }
        }
        return true
    }

    private fun filterEndpoint(state: PropagationState, edge: Int, node: Int): Boolean = when {
        state.litFalse(node) -> pin(state, Lit.negate(edge), intArrayOf(node))
        state.litTrue(edge) && !state.litTrue(node) -> pin(state, node, intArrayOf(Lit.negate(edge)))
        else -> true
    }

    private fun filterRoot(state: PropagationState): Boolean {
        if (!state.tightenIntMin(tree.root, 1L) || !state.tightenIntMax(tree.root, tree.nodes.size.toLong())) return false
        for (node in tree.nodes.indices) {
            state.checkFiniteWork()
            val rootValue = node + 1L
            val lit = tree.nodes[node]
            if (state.litFalse(lit) && rootValue in state.intDomains[tree.root] &&
                !pin(state, Lit.negate(rootEquals(state, node)), intArrayOf(lit))
            ) return false
        }
        val domain = state.intDomains[tree.root]
        if (domain.min != domain.max) return true
        val node = domain.min.toInt() - 1
        return state.litTrue(tree.nodes[node]) ||
            pin(state, tree.nodes[node], intArrayOf(Lit.negate(rootEquals(state, node))))
    }

    private fun filterConnectivity(state: PropagationState): Boolean {
        var anchor = -1
        for (node in tree.nodes.indices) {
            state.checkFiniteWork()
            val lit = tree.nodes[node]
            excludedNode[node] = state.litFalse(lit)
            if (anchor < 0 && state.litTrue(lit)) anchor = node
        }
        for (edge in tree.edges.indices) {
            state.checkFiniteWork()
            excludedEdge[edge] = state.litFalse(tree.edges[edge])
        }
        dfs.reset()
        return if (anchor >= 0) filterFromAnchor(state, anchor) else filterWithoutAnchor(state)
    }

    private fun filterFromAnchor(state: PropagationState, anchor: Int): Boolean {
        if (!dfs.walk(
                state, anchor, ::available,
                discover = { node -> terminal[node] = if (state.litTrue(tree.nodes[node])) node else -1 },
                backEdge = { _, _, _ -> true },
                finish = { child, parent -> filterCut(state, anchor, child, parent) },
            )
        ) return false
        var reason: IntArray? = null
        for (node in tree.nodes.indices) {
            state.checkFiniteWork()
            if (excludedNode[node] || dfs.entry[node] >= 0 || state.litFalse(tree.nodes[node])) continue
            val premises = reason ?: cutReason(state, 0, dfs.visited)
                .add(Lit.negate(tree.nodes[anchor])).toArray().also { reason = it }
            if (!pin(state, Lit.negate(tree.nodes[node]), premises)) return false
        }
        return true
    }

    private fun filterCut(state: PropagationState, anchor: Int, child: Int, parent: Int): Boolean {
        val required = terminal[child]
        if (required < 0) return true
        terminal[parent] = required
        val edge = dfs.parentEdge[child]
        if (dfs.low[child] > dfs.entry[parent] && !state.litTrue(tree.edges[edge])) {
            val reason = cutReason(state, dfs.entry[child], dfs.exit[child], skipEdge = edge)
            requireTerminals(reason, anchor, required)
            if (!pin(state, tree.edges[edge], reason.toArray())) return false
        }
        if (dfs.low[child] < dfs.entry[parent] || state.litTrue(tree.nodes[parent])) return true
        val reason = cutReason(state, dfs.entry[child], dfs.exit[child], skipNode = parent)
        requireTerminals(reason, anchor, required)
        return pin(state, tree.nodes[parent], reason.toArray())
    }

    private fun requireTerminals(reason: TreeReason, a: Int, b: Int) {
        reason.add(Lit.negate(tree.nodes[a]))
        reason.add(Lit.negate(tree.nodes[b]))
    }

    private fun filterWithoutAnchor(state: PropagationState): Boolean {
        for (start in tree.nodes.indices) {
            state.checkFiniteWork()
            if (excludedNode[start] || dfs.entry[start] >= 0) continue
            val begin = dfs.visited
            var hasRoot = false
            dfs.walk(
                state, start, ::available,
                discover = { if (it + 1L in state.intDomains[tree.root]) hasRoot = true },
                backEdge = { _, _, _ -> true },
                finish = { _, _ -> true },
            )
            if (!hasRoot && !pruneRootlessComponent(state, begin, dfs.visited)) return false
        }
        return true
    }

    private fun pruneRootlessComponent(state: PropagationState, begin: Int, end: Int): Boolean {
        val reason = cutReason(state, begin, end)
        val domain = state.intDomains[tree.root]
        var excludedBelow = false
        var excludedAbove = false
        for (i in begin until end) {
            state.checkFiniteWork()
            val node = dfs.order[i]
            val value = node + 1L
            when {
                value < domain.min -> excludedBelow = true
                value > domain.max -> excludedAbove = true
                else -> reason.add(rootEquals(state, node))
            }
        }
        if (excludedBelow) reason.add(Lit.make(state.atomVarGe(tree.root, domain.min), false))
        if (excludedAbove) reason.add(Lit.make(state.atomVarLe(tree.root, domain.max), false))
        val premises = reason.toArray()
        for (i in begin until end) {
            state.checkFiniteWork()
            if (!pin(state, Lit.negate(tree.nodes[dfs.order[i]]), premises)) return false
        }
        return true
    }

    private fun available(edge: Int, other: Int): Boolean = !excludedEdge[edge] && !excludedNode[other]

    // The DFS interval is closed in the possible graph after deleting the proposed bridge or articulation.
    private fun cutReason(
        state: PropagationState,
        begin: Int,
        end: Int,
        skipEdge: Int = -1,
        skipNode: Int = -1,
    ): TreeReason {
        val reason = TreeReason()
        for (i in begin until end) {
            val node = dfs.order[i]
            for (arc in graph.starts[node] until graph.starts[node + 1]) {
                state.checkFiniteWork()
                val edge = graph.incident[arc]
                val other = graph.other(edge, node)
                if (edge == skipEdge || other == skipNode || dfs.entry[other] in begin until end) continue
                reason.add(if (excludedNode[other]) tree.nodes[other] else tree.edges[edge])
            }
        }
        return reason
    }

    private fun filterCycles(state: PropagationState): Boolean {
        dfs.reset()
        for (start in tree.nodes.indices) {
            state.checkFiniteWork()
            if (dfs.entry[start] >= 0) continue
            if (!dfs.walk(
                    state, start, available = { edge, _ -> state.litTrue(tree.edges[edge]) },
                    discover = { forestRoot[it] = start },
                    backEdge = { edge, a, b -> pin(state, Lit.negate(tree.edges[edge]), pathReason(state, a, b)) },
                    finish = { _, _ -> true },
                )
            ) return false
        }
        for (edge in tree.edges.indices) {
            state.checkFiniteWork()
            val a = tree.from[edge]
            val b = tree.to[edge]
            val lit = tree.edges[edge]
            if (forestRoot[a] != forestRoot[b] || state.litFalse(lit) || state.litTrue(lit)) continue
            if (!pin(state, Lit.negate(lit), pathReason(state, a, b))) return false
        }
        return true
    }

    private fun pathReason(state: PropagationState, a: Int, b: Int): IntArray {
        val reason = TreeReason()
        var u = a
        var v = b
        while (u != v) {
            state.checkFiniteWork()
            if (dfs.depth[u] < dfs.depth[v]) {
                val swap = u
                u = v
                v = swap
            }
            val edge = dfs.parentEdge[u]
            reason.add(Lit.negate(tree.edges[edge]))
            u = graph.other(edge, u)
        }
        return reason.toArray()
    }

    private fun rootEquals(state: PropagationState, node: Int): Int =
        Lit.make(state.atomVarEq(tree.root, node + 1L), true)

    private fun pin(state: PropagationState, literal: Int, premises: IntArray): Boolean {
        if (state.pinLit(literal, premises)) return true
        failure = premises + literal
        return false
    }

    private companion object {
        val EMPTY = IntArray(0)
    }
}

private class TreeReason {
    private val seen = IntHashSet()
    private val literals = IntArrayList()

    fun add(literal: Int): TreeReason {
        if (seen.add(literal)) literals.add(literal)
        return this
    }

    fun toArray(): IntArray = literals.toIntArray()
}
