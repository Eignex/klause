package com.eignex.klause.factor.tree

import com.eignex.klause.ir.Lit
import com.eignex.klause.propagation.InterruptiblePropagator
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.ReasonLiterals
import com.eignex.klause.propagation.checkFiniteWork
import com.eignex.klause.propagation.lazyReason

internal class RootedTreePropagator(tree: RootedTree) : InterruptiblePropagator {
    private val graph = TreeGraph(tree)

    override fun propagate(state: PropagationState, factorId: Int): Boolean {
        state.finiteWork.begin()
        val scratch = (state.refPayload[factorId] as? TreePropagation)
            ?: TreePropagation(graph).also { state.refPayload[factorId] = it }
        val ok = scratch.propagate(state, factorId)
        if (!ok) scratch.failure?.let { state.propagatorFailures[this] = it }
        return ok
    }

    override fun interrupted(state: PropagationState, factorId: Int) = Unit

    override fun conflictReason(state: PropagationState, factorId: Int): IntArray? =
        state.propagatorFailures[this]

    override fun explain(
        state: PropagationState,
        factorId: Int,
        payload: IntArray,
        atTrail: Int,
        atLevel: Int,
    ): IntArray = (state.refPayload[factorId] as TreePropagation).explain(state, payload, atTrail)
}

private class TreePropagation(private val graph: TreeGraph) {
    private val tree = graph.tree
    private val dfs = TreeDfs(graph)
    private val excludedNode = BooleanArray(tree.nodes.size)
    private val excludedEdge = BooleanArray(tree.edges.size)
    private val terminal = IntArray(tree.nodes.size)
    private val forest = TreeComponents(tree.nodes.size)
    private val explainer by lazy(LazyThreadSafetyMode.NONE) { TreeExplainer(graph) }
    var failure: IntArray? = null
        private set

    fun propagate(state: PropagationState, factorId: Int): Boolean {
        failure = null
        return filterEndpoints(state) && filterRoot(state) &&
            filterConnectivity(state, factorId) && filterCycles(state, factorId)
    }

    fun explain(state: PropagationState, payload: IntArray, atTrail: Int): IntArray = when (payload[0]) {
        CUT_EDGE -> explainer.cut(state, atTrail, payload[2], payload[3], skipEdge = payload[1])
        CUT_NODE -> explainer.cut(state, atTrail, payload[2], payload[3], skipNode = payload[1])
        else -> explainer.cycle(state, atTrail, payload[1])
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
        if (!restrictRootBounds(state)) return false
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

    private fun restrictRootBounds(state: PropagationState): Boolean {
        if (!state.tightenIntMin(tree.root, 1L, EMPTY)) {
            failure = intArrayOf(Lit.make(state.atomVarGe(tree.root, 1L), true))
            return false
        }
        val upper = tree.nodes.size.toLong()
        if (!state.tightenIntMax(tree.root, upper, EMPTY)) {
            failure = intArrayOf(Lit.make(state.atomVarLe(tree.root, upper), true))
            return false
        }
        return true
    }

    private fun filterConnectivity(state: PropagationState, factorId: Int): Boolean {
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
        return if (anchor >= 0) filterFromAnchor(state, factorId, anchor) else filterWithoutAnchor(state)
    }

    private fun filterFromAnchor(state: PropagationState, factorId: Int, anchor: Int): Boolean {
        if (!dfs.walk(
                state, anchor, ::available,
                discover = { node -> terminal[node] = if (state.litTrue(tree.nodes[node])) node else -1 },
                finish = { child, parent -> filterCut(state, factorId, anchor, child, parent) },
            )
        ) return false
        var reason: IntArray? = null
        for (node in tree.nodes.indices) {
            state.checkFiniteWork()
            if (excludedNode[node] || dfs.entry[node] >= 0 || state.litFalse(tree.nodes[node])) continue
            val premises = reason ?: cutReason(state, 0, dfs.visited)
                .apply { add(Lit.negate(tree.nodes[anchor])) }.literals().also { reason = it }
            if (!pin(state, Lit.negate(tree.nodes[node]), premises)) return false
        }
        return true
    }

    private fun filterCut(state: PropagationState, factorId: Int, anchor: Int, child: Int, parent: Int): Boolean {
        val required = terminal[child]
        if (required < 0) return true
        terminal[parent] = required
        val edge = dfs.parentEdge[child]
        if (dfs.low[child] > dfs.entry[parent] && !state.litTrue(tree.edges[edge]) &&
            !pinGraph(state, factorId, tree.edges[edge], intArrayOf(CUT_EDGE, edge, anchor, required))
        ) return false
        if (dfs.low[child] < dfs.entry[parent] || state.litTrue(tree.nodes[parent])) return true
        return pinGraph(state, factorId, tree.nodes[parent], intArrayOf(CUT_NODE, parent, anchor, required))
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
        val premises = reason.literals()
        for (i in begin until end) {
            state.checkFiniteWork()
            if (!pin(state, Lit.negate(tree.nodes[dfs.order[i]]), premises)) return false
        }
        return true
    }

    private fun available(edge: Int, other: Int): Boolean = !excludedEdge[edge] && !excludedNode[other]

    private fun cutReason(state: PropagationState, begin: Int, end: Int): ReasonLiterals {
        val reason = ReasonLiterals()
        for (i in begin until end) {
            val node = dfs.order[i]
            for (arc in graph.starts[node] until graph.starts[node + 1]) {
                state.checkFiniteWork()
                val edge = graph.incident[arc]
                val other = graph.other(edge, node)
                if (dfs.entry[other] in begin until end) continue
                reason.add(if (excludedNode[other]) tree.nodes[other] else tree.edges[edge])
            }
        }
        return reason
    }

    private fun filterCycles(state: PropagationState, factorId: Int): Boolean {
        forest.reset()
        var selected = 0
        for (edge in tree.edges.indices) {
            state.checkFiniteWork()
            val lit = tree.edges[edge]
            if (!state.litTrue(lit)) continue
            selected++
            if (!forest.join(tree.from[edge], tree.to[edge])) {
                return pinGraph(state, factorId, Lit.negate(lit), intArrayOf(CYCLE, edge))
            }
        }
        if (selected == 0) return true
        for (edge in tree.edges.indices) {
            state.checkFiniteWork()
            val lit = tree.edges[edge]
            if (state.litFalse(lit) || state.litTrue(lit) || !forest.connected(tree.from[edge], tree.to[edge])) continue
            if (!pinGraph(state, factorId, Lit.negate(lit), intArrayOf(CYCLE, edge))) return false
        }
        return true
    }

    private fun pinGraph(state: PropagationState, factorId: Int, conclusion: Int, payload: IntArray): Boolean {
        val premises = when {
            state.litFalse(conclusion) -> explain(state, payload, state.undo.size)
            state.currentLevel == 0 -> null
            state.undoLogging -> state.lazyReason(payload, factorId)
            else -> explain(state, payload, state.undo.size)
        }
        return pin(state, conclusion, premises)
    }

    private fun rootEquals(state: PropagationState, node: Int): Int =
        Lit.make(state.atomVarEq(tree.root, node + 1L), true)

    private fun pin(state: PropagationState, literal: Int, premises: IntArray?): Boolean {
        if (state.pinLit(literal, premises)) return true
        failure = (premises ?: EMPTY) + literal
        return false
    }

    private companion object {
        const val CUT_EDGE = 0
        const val CUT_NODE = 1
        const val CYCLE = 2
        val EMPTY = IntArray(0)
    }
}
