package com.eignex.klause.arithmetic.difference

import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.stoppedAfter
import com.eignex.util.arrays.binarySearchInt
import com.eignex.util.collections.IntHashSet
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.gcdMagnitude
import com.eignex.util.numbers.mulExactOrNull

internal class RealDifferenceLongScale(
    val denominator: Long,
    val edgeWeights: LongArray,
    val disequalityBounds: LongArray,
)

internal class RealDifferenceFragment(
    val edges: List<RealDifferenceEdge>,
    val disequalities: List<RealDifferenceDisequality> = emptyList(),
) {
    val nodes: IntArray = run {
        val seen = IntHashSet()
        for (e in edges) {
            if (e.source != ZERO) seen.add(e.source)
            if (e.target != ZERO) seen.add(e.target)
        }
        for (d in disequalities) {
            if (d.source != ZERO) seen.add(d.source)
            if (d.target != ZERO) seen.add(d.target)
        }
        seen.toIntArray().also { it.sort() }
    }

    val numNodes: Int get() = nodes.size + 1

    val zeroNode: Int get() = nodes.size

    fun nodeOf(endpoint: Int): Int =
        if (endpoint == ZERO) zeroNode else nodes.binarySearchInt(endpoint).coerceAtLeast(-1)

    fun graph(): RealDifferenceGraph {
        val g = RealDifferenceGraph(numNodes)
        for (e in edges) g.addEdge(nodeOf(e.source), nodeOf(e.target), e.bound, e.strict)
        return g
    }

    // Scales every rational bound by a single positive integer denominator when the resulting
    // weights stay inside the safe potential margin, keeping the hot path in primitive Longs.
    @Suppress("ReturnCount")
    fun longScale(stop: ExecutionControl = ExecutionControl.Never): RealDifferenceLongScale? {
        val room = Long.MAX_VALUE / (8L * (numNodes + 1).toLong())
        var commonDen = 1L
        for (e in edges) {
            if (stop.stoppedAfter()) return null
            commonDen = lcmPositiveOrNull(commonDen, e.bound.denominatorLongOrNull() ?: return null) ?: return null
            if (commonDen > room) return null
        }
        for (d in disequalities) {
            if (stop.stoppedAfter()) return null
            commonDen = lcmPositiveOrNull(commonDen, d.bound.denominatorLongOrNull() ?: return null) ?: return null
            if (commonDen > room) return null
        }
        val edgeWeights = LongArray(edges.size)
        for (i in edges.indices) {
            if (stop.stoppedAfter()) return null
            val scaled = scaleBoundOrNull(edges[i].bound, commonDen, room) ?: return null
            edgeWeights[i] = scaled
        }
        val disequalityBounds = LongArray(disequalities.size)
        for (i in disequalities.indices) {
            if (stop.stoppedAfter()) return null
            val scaled = scaleBoundOrNull(disequalities[i].bound, commonDen, room) ?: return null
            disequalityBounds[i] = scaled
        }
        return RealDifferenceLongScale(commonDen, edgeWeights, disequalityBounds)
    }

    internal companion object {
        const val ZERO: Int = -1
    }
}

private fun lcmPositiveOrNull(a: Long, b: Long): Long? {
    if (b <= 0L) return null
    if (a == b || b == 1L) return a
    if (a == 1L) return b
    val g = gcdMagnitude(a, b).toLong()
    return mulExactOrNull(a / g, b)
}

private fun scaleBoundOrNull(bound: BigFraction, commonDen: Long, room: Long): Long? {
    val num = bound.numeratorLongOrNull() ?: return null
    val den = bound.denominatorLongOrNull() ?: return null
    val factor = commonDen / den
    val scaled = mulExactOrNull(num, factor) ?: return null
    return scaled.takeIf { it in -room..room }
}
