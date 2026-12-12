package com.eignex.klause.formats

import com.eignex.klause.ir.LinearSourceExtension
import com.eignex.util.numbers.BigFraction

internal class MipOrderedSet(
    val name: String,
    val adjacentPair: Boolean,
    members: List<Pair<String, BigFraction>>,
    error: (String) -> Nothing,
) {
    val columns: List<String>

    init {
        if (members.isEmpty()) error("ordered set '$name' has no members")
        val ordered = members.sortedWith { first, second -> first.second.compareTo(second.second) }
        columns = ordered.map { it.first }
        if (columns.distinct().size != columns.size) error("ordered set '$name' repeats a column")
        if (ordered.zipWithNext().any { (first, second) -> first.second == second.second }) {
            error("ordered set '$name' repeats a weight")
        }
    }

    inline fun capture(column: (String) -> Int): LinearSourceExtension.OrderedSet =
        LinearSourceExtension.OrderedSet(columns.map(column), adjacentPair)
}
