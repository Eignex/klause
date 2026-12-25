package com.eignex.klause.arithmetic.difference

import com.eignex.util.arrays.binarySearchInt
import com.eignex.util.collections.IntHashSet

internal class DifferenceFragment(val edges: List<DifferenceEdge>) {
    val nodes: IntArray = run {
        val seen = IntHashSet()
        for (e in edges) {
            if (e.source != ZERO) seen.add(e.source)
            if (e.target != ZERO) seen.add(e.target)
        }
        seen.toIntArray().also { it.sort() }
    }

    val numNodes: Int get() = nodes.size + 1

    val zeroNode: Int get() = nodes.size

    fun nodeOf(endpoint: Int): Int =
        if (endpoint == ZERO) zeroNode else nodes.binarySearchInt(endpoint).coerceAtLeast(-1)

    fun carriesAPotential(): Boolean = numNodes > 0 && edges.none { it.exceedsPotentialBound() }

    private fun potentialBoundLimit(): Long = Long.MAX_VALUE / (8L * (numNodes + 1).toLong())

    private fun DifferenceEdge.exceedsPotentialBound(): Boolean {
        val limit = potentialBoundLimit()
        return bound < -limit || bound > limit
    }

    fun graph(): DifferenceGraph {
        val g = DifferenceGraph(numNodes)
        for (e in edges) g.addEdge(nodeOf(e.source), nodeOf(e.target), e.bound)
        return g
    }

    internal companion object {
        const val ZERO: Int = -1
    }
}
