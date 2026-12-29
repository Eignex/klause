package com.eignex.klause.arithmetic.difference

import com.eignex.klause.util.ExecutionControl
import com.eignex.util.arrays.binarySearchInt
import com.eignex.util.collections.IntHashSet
import com.eignex.util.numbers.BigFraction

// One constraint `target - source <= bound`, or `<` when `strict`, that holds while the literal `guard` does.
internal abstract class DifferenceConstraint(
    val source: Int,
    val target: Int,
    val strict: Boolean,
    val guard: Int,
    val domainBound: Boolean,
)

// Every bound as a multiple of `1 / denominator`.
internal class DifferenceLongScale(
    val denominator: Long,
    val edgeWeights: LongArray,
    val disequalityBounds: LongArray,
)

// Difference constraints over the variables they mention and one zero node, for either kind of number.
internal abstract class DifferenceSystem<out E : DifferenceConstraint>(
    val edges: List<E>,
    val disequalities: List<RealDifferenceDisequality>,
    extraNodes: IntArray = IntArray(0),
) {
    val nodes: IntArray = run {
        val seen = IntHashSet()
        for (e in edges) {
            if (e.source != DifferenceFragment.ZERO) seen.add(e.source)
            if (e.target != DifferenceFragment.ZERO) seen.add(e.target)
        }
        for (d in disequalities) {
            if (d.source != DifferenceFragment.ZERO) seen.add(d.source)
            if (d.target != DifferenceFragment.ZERO) seen.add(d.target)
        }
        for (node in extraNodes) {
            if (node != DifferenceFragment.ZERO) seen.add(node)
        }
        seen.toIntArray().also { it.sort() }
    }

    val numNodes: Int get() = nodes.size + 1

    val zeroNode: Int get() = nodes.size

    // The largest weight of which a sum over every node stays far inside `Long`.
    internal val weightRoom: Long get() = Long.MAX_VALUE / (8L * (numNodes + 1).toLong())

    // Whether the variables take integer values only.
    abstract val integral: Boolean

    fun nodeOf(endpoint: Int): Int =
        if (endpoint == DifferenceFragment.ZERO) zeroNode else nodes.binarySearchInt(endpoint).coerceAtLeast(-1)

    abstract fun exactBound(edge: Int): BigFraction

    // Null when no common denominator keeps every bound within `weightRoom`.
    abstract fun longScale(stop: ExecutionControl = ExecutionControl.Never): DifferenceLongScale?
}
