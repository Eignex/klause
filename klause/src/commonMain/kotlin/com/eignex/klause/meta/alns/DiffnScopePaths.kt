package com.eignex.klause.meta.alns

import com.eignex.klause.arithmetic.difference.DifferenceEdge
import com.eignex.klause.arithmetic.difference.DifferenceLongHeap
import com.eignex.klause.ir.Lit
import com.eignex.klause.propagation.Assumptions
import com.eignex.klause.solver.Sample
import com.eignex.util.collections.IntArrayList
import com.eignex.util.numbers.addExactOrNull
import com.eignex.util.numbers.subExactOrNull

internal class DiffnScopePaths(private val center: Sample) {
    private class Arc(val target: Int, val slack: Long)

    private val edges = arrayOfNulls<MutableList<Arc>>(center.numIntVars)

    fun add(edge: DifferenceEdge) {
        if (edge.domainBound || edge.source !in edges.indices || edge.target !in edges.indices) return
        if (edge.guard != DifferenceEdge.ALWAYS &&
            center.boolValue(Lit.variable(edge.guard)) != Lit.isPositive(edge.guard)
        ) return
        val difference = subExactOrNull(center.intValue(edge.target), center.intValue(edge.source)) ?: return
        val slack = subExactOrNull(edge.bound, difference) ?: return
        if (slack < 0L) return
        val outgoing = edges[edge.source] ?: ArrayList<Arc>().also { edges[edge.source] = it }
        outgoing.add(Arc(edge.target, slack))
    }

    // The incumbent is a feasible potential for every admitted arc. The least total slack from end to origin
    // gives the strongest lower span bound in this slice's graph. Traverse its support from origin back to end.
    suspend fun SequenceScope<Assumptions?>.support(origin: Int, end: Int, length: Long): IntArray {
        if (end !in edges.indices || edges[end] == null || length <= 0L) return IntArray(0)
        repeat(edges.size) { yield(null) }
        val distance = LongArray(edges.size) { length }
        val parent = IntArray(edges.size) { -1 }
        val pending = DifferenceLongHeap(edges.size)
        distance[end] = 0L
        pending.push(end, 0L)
        while (!pending.isEmpty()) {
            yield(null)
            val source = pending.pop()
            if (source == origin) {
                val path = IntArrayList()
                var vertex = origin
                while (vertex != end) {
                    yield(null)
                    path.add(vertex)
                    vertex = parent[vertex]
                }
                return path.toIntArray()
            }
            for (edge in edges[source].orEmpty()) {
                yield(null)
                val next = addExactOrNull(distance[source], edge.slack) ?: continue
                if (next >= distance[edge.target]) continue
                distance[edge.target] = next
                parent[edge.target] = source
                pending.push(edge.target, next)
            }
        }
        return IntArray(0)
    }
}
