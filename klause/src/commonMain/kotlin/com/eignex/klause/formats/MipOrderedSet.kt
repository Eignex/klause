package com.eignex.klause.formats

import com.eignex.klause.ir.LinearSourceExtension
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.stoppedAfter
import com.eignex.util.numbers.BigFraction

internal data class MipOrderedSet(
    val name: String,
    val adjacentPair: Boolean,
    val members: List<Pair<String, SourceNumber?>>,
    val explicitWeights: Boolean = true,
) : MipGeneralRelation {
    override fun capture(
        column: (String) -> Int,
        cancellation: ExecutionControl,
        error: (String) -> Nothing,
    ): LinearSourceExtension.OrderedSet? = try {
        captureUnchecked(column, cancellation, error)
    } catch (_: SourceNumberInterrupted) {
        null
    }

    private fun captureUnchecked(
        column: (String) -> Int,
        cancellation: ExecutionControl,
        error: (String) -> Nothing,
    ): LinearSourceExtension.OrderedSet? {
        if (cancellation()) return null
        if (members.isEmpty()) error("ordered set '$name' has no members")
        val checkpoint = cancellation.sourceNumberCheckpoint()
        val seen = HashSet<String>(members.size)
        val materialized = ArrayList<Pair<String, BigFraction?>>(members.size)
        for ((member, weight) in members) {
            if (cancellation.stoppedAfter()) return null
            if (!seen.add(member)) error("ordered set '$name' repeats a column")
            materialized.add(member to weight?.toFraction(checkpoint))
        }
        val ordered = if (!explicitWeights) {
            materialized
        } else {
            mergeSortByWeight(materialized, cancellation) ?: return null
        }
        val columns = ArrayList<Int>(ordered.size)
        var previousWeight: BigFraction? = null
        for ((member, weight) in ordered) {
            if (cancellation.stoppedAfter()) return null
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
                if (cancellation.stoppedAfter()) return null
                val first = requireNotNull(source[i].second)
                val second = requireNotNull(source[j].second)
                target[k++] = if (first <= second) source[i++] else source[j++]
            }
            while (i < mid) {
                if (cancellation.stoppedAfter()) return null
                target[k++] = source[i++]
            }
            while (j < right) {
                if (cancellation.stoppedAfter()) return null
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
