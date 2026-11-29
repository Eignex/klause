package com.eignex.klause.factor.tree

import com.eignex.klause.factor.compressViolation
import com.eignex.klause.ir.Lit
import com.eignex.klause.localsearch.Invariant
import com.eignex.klause.localsearch.LocalSearchState

internal class RootedTreeInvariant(private val tree: RootedTree) : Invariant {
    override fun initialize(state: LocalSearchState, factorId: Int) {
        state.refPayload[factorId] = TreeScore(tree.nodes.size)
        refresh(state, factorId)
    }

    override fun isViolated(state: LocalSearchState, factorId: Int): Boolean = state.intPayload[factorId] != 0

    override fun violationDegree(state: LocalSearchState, factorId: Int): Int = state.intPayload[factorId]

    override fun deltaIfBoolFlipped(state: LocalSearchState, factorId: Int, boolVar: Int): Int =
        score(state, factorId, flipped = boolVar) - state.intPayload[factorId]

    override fun deltaIfIntSet(state: LocalSearchState, factorId: Int, intVar: Int, newValue: Long): Int =
        score(state, factorId, root = newValue) - state.intPayload[factorId]

    override fun applyBoolFlip(state: LocalSearchState, factorId: Int, boolVar: Int): Int = refresh(state, factorId)

    override fun applyIntSet(state: LocalSearchState, factorId: Int, intVar: Int, oldValue: Long): Int =
        refresh(state, factorId)

    private fun refresh(state: LocalSearchState, factorId: Int): Int =
        score(state, factorId).also { state.intPayload[factorId] = it }

    private fun score(
        state: LocalSearchState,
        factorId: Int,
        flipped: Int = -1,
        root: Long = state.assignment.intValue(tree.root),
    ): Int {
        val scratch = state.refPayload[factorId] as TreeScore
        return compressViolation(
            scratch.measure(tree, root) { lit ->
                val variable = Lit.variable(lit)
                Lit.evaluate(lit, state.assignment.boolValue(variable) xor (variable == flipped))
            },
            state.violationSoftCap,
        )
    }
}

private class TreeScore(size: Int) {
    private val parent = IntArray(size)

    inline fun measure(tree: RootedTree, root: Long, selected: (Int) -> Boolean): Long {
        var components = 0
        for (node in tree.nodes.indices) {
            val present = selected(tree.nodes[node])
            if (present) components++
            parent[node] = if (present) -1 else ABSENT
        }
        var defects = 0L
        for (edge in tree.edges.indices) {
            if (!selected(tree.edges[edge])) continue
            if (join(tree.from[edge], tree.to[edge])) components-- else defects++
        }
        val validRoot = root in 1L..parent.size.toLong() && parent[root.toInt() - 1] != ABSENT
        return defects + (components - 1).coerceAtLeast(0) + if (validRoot) 0 else 1
    }

    private fun join(a: Int, b: Int): Boolean {
        if (parent[a] == ABSENT || parent[b] == ABSENT) return false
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

    private companion object {
        const val ABSENT = Int.MIN_VALUE
    }
}
