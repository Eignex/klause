package com.eignex.klause.arithmetic.difference

import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.lcmOrNull
import com.eignex.klause.util.stoppedAfter
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.mulExactOrNull

internal class RealDifferenceFragment private constructor(
    private val mutableEdges: MutableList<RealDifferenceEdge>,
    private val mutableDisequalities: MutableList<RealDifferenceDisequality>,
    extraNodes: IntArray,
) : DifferenceSystem<RealDifferenceEdge>(mutableEdges, mutableDisequalities, extraNodes) {
    internal constructor(
        edges: List<RealDifferenceEdge>,
        disequalities: List<RealDifferenceDisequality> = emptyList(),
        extraNodes: IntArray = IntArray(0),
    ) : this(ArrayList(edges), ArrayList(disequalities), extraNodes)

    override val integral: Boolean get() = false

    override fun exactBound(edge: Int): BigFraction = edges[edge].bound

    internal fun appendEdge(edge: RealDifferenceEdge): Int {
        val index = mutableEdges.size
        mutableEdges.add(edge)
        return index
    }

    internal fun appendDisequality(disequality: RealDifferenceDisequality): Int {
        val index = mutableDisequalities.size
        mutableDisequalities.add(disequality)
        return index
    }

    // Scales every rational bound by a single positive integer denominator when the resulting
    // weights stay inside the safe potential margin, keeping the hot path in primitive Longs.
    @Suppress("ReturnCount")
    override fun longScale(stop: ExecutionControl): DifferenceLongScale? {
        val room = weightRoom
        var commonDen = 1L
        for (e in edges) {
            if (stop.stoppedAfter()) return null
            commonDen = lcmOrNull(commonDen, e.bound.denominatorLongOrNull() ?: return null) ?: return null
            if (commonDen > room) return null
        }
        for (d in disequalities) {
            if (stop.stoppedAfter()) return null
            commonDen = lcmOrNull(commonDen, d.bound.denominatorLongOrNull() ?: return null) ?: return null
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
        return DifferenceLongScale(commonDen, edgeWeights, disequalityBounds)
    }

    internal companion object {
        const val ZERO: Int = DifferenceFragment.ZERO
    }
}

internal fun scaleBoundOrNull(bound: BigFraction, commonDen: Long, room: Long): Long? {
    val num = bound.numeratorLongOrNull() ?: return null
    val den = bound.denominatorLongOrNull() ?: return null
    val factor = commonDen / den
    val scaled = mulExactOrNull(num, factor) ?: return null
    return scaled.takeIf { it in -room..room }
}
