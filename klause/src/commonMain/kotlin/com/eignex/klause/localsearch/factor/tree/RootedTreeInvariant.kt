package com.eignex.klause.localsearch.factor.tree

import com.eignex.klause.factor.tree.RootedTree
import com.eignex.klause.factor.tree.TreeComponents
import com.eignex.klause.ir.Lit
import com.eignex.klause.localsearch.Invariant
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.factor.compressViolation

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

    override fun applyBoolFlip(state: LocalSearchState, factorId: Int, boolVar: Int): Unit = refresh(state, factorId)

    override fun applyIntSet(state: LocalSearchState, factorId: Int, intVar: Int, oldValue: Long): Unit =
        refresh(state, factorId)

    private fun refresh(state: LocalSearchState, factorId: Int) {
        state.intPayload[factorId] = score(state, factorId)
    }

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
    private val present = BooleanArray(size)
    private val components = TreeComponents(size)

    inline fun measure(tree: RootedTree, root: Long, selected: (Int) -> Boolean): Long {
        var count = 0
        components.reset()
        for (node in tree.nodes.indices) {
            present[node] = selected(tree.nodes[node])
            if (present[node]) count++
        }
        var defects = 0L
        for (edge in tree.edges.indices) {
            if (!selected(tree.edges[edge])) continue
            val a = tree.from[edge]
            val b = tree.to[edge]
            if (present[a] && present[b] && components.join(a, b)) count-- else defects++
        }
        val validRoot = root in 1L..present.size.toLong() && present[root.toInt() - 1]
        return defects + (count - 1).coerceAtLeast(0) + if (validRoot) 0 else 1
    }
}
