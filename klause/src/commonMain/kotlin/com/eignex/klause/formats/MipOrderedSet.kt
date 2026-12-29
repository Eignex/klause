package com.eignex.klause.formats

import com.eignex.klause.ir.LinearSourceExtension
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.stableMergeSort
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

// A merge keeps weight ordering cancellable at every member it places.
private fun mergeSortByWeight(
    items: List<Pair<String, BigFraction?>>,
    cancellation: ExecutionControl,
): List<Pair<String, BigFraction?>>? {
    val order = stableMergeSort(
        IntArray(items.size) { it },
        IntArray(items.size),
        leftFirst = { a, b -> requireNotNull(items[a].second) <= requireNotNull(items[b].second) },
        placed = { if (cancellation.stoppedAfter()) return null },
    )
    return order.map { items[it] }
}
