package com.eignex.klause.arithmetic.difference

import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.stoppedAfter
import com.eignex.util.numbers.BigFraction

internal class DifferenceFragment(edges: List<DifferenceEdge>) : DifferenceSystem<DifferenceEdge>(edges, emptyList()) {
    override val integral: Boolean get() = true

    fun carriesAPotential(): Boolean {
        val room = weightRoom
        return edges.all { it.bound in -room..room }
    }

    override fun exactBound(edge: Int): BigFraction = BigFraction.ofLong(edges[edge].bound)

    override fun longScale(stop: ExecutionControl): DifferenceLongScale? {
        if (stop.stoppedAfter(edges.size.toLong()) || !carriesAPotential()) return null
        return DifferenceLongScale(1L, LongArray(edges.size) { edges[it].bound }, LongArray(0))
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
