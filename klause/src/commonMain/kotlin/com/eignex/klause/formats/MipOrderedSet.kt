package com.eignex.klause.formats

import com.eignex.klause.ir.LinearSourceExtension
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction

internal data class MipOrderedSet(
    val name: String,
    val adjacentPair: Boolean,
    val members: List<Pair<String, BigFraction?>>,
    val explicitWeights: Boolean = true,
) : MipGeneralRelation {
    override fun capture(
        column: (String) -> Int,
        cancellation: ExecutionControl,
        error: (String) -> Nothing,
    ): LinearSourceExtension.OrderedSet? {
        if (cancellation()) return null
        if (members.isEmpty()) error("ordered set '$name' has no members")
        val seen = HashSet<String>(members.size)
        for ((member, _) in members) {
            cancellation.charge(1L)
            if (cancellation()) return null
            if (!seen.add(member)) error("ordered set '$name' repeats a column")
        }
        val ordered = if (!explicitWeights) {
            members
        } else {
            mergeSortByWeight(members, cancellation) ?: return null
        }
        val columns = ArrayList<Int>(ordered.size)
        var previousWeight: BigFraction? = null
        for ((member, weight) in ordered) {
            cancellation.charge(1L)
            if (cancellation()) return null
            if (explicitWeights) {
                val current = requireNotNull(weight)
                if (previousWeight != null && previousWeight == current) {
                    error("ordered set '$name' repeats a weight")
                }
                previousWeight = current
            }
            columns.add(column(member))
        }
        return LinearSourceExtension.OrderedSet(columns, adjacentPair)
    }
}

// Bottom-up merge sort keeps weight ordering cancellable at every comparison.
private fun mergeSortByWeight(
    items: List<Pair<String, BigFraction?>>,
    cancellation: ExecutionControl,
): List<Pair<String, BigFraction?>>? {
    val size = items.size
    if (size <= 1) return items
    var source = items.toTypedArray()
    var target = arrayOfNulls<Pair<String, BigFraction?>>(size)
    var width = 1
    while (width < size) {
        var left = 0
        while (left < size) {
            val mid = minOf(left + width, size)
            val right = minOf(left + 2 * width, size)
            var i = left
            var j = mid
            var k = left
            while (i < mid && j < right) {
                cancellation.charge(1L)
                if (cancellation()) return null
                val first = requireNotNull(source[i].second)
                val second = requireNotNull(source[j].second)
                target[k++] = if (first <= second) source[i++] else source[j++]
            }
            while (i < mid) {
                cancellation.charge(1L)
                if (cancellation()) return null
                target[k++] = source[i++]
            }
            while (j < right) {
                cancellation.charge(1L)
                if (cancellation()) return null
                target[k++] = source[j++]
            }
            left += 2 * width
        }
        @Suppress("UNCHECKED_CAST")
        val nextSource = target as Array<Pair<String, BigFraction?>>
        target = arrayOfNulls(size)
        source = nextSource
        width *= 2
    }
    return source.asList()
}
