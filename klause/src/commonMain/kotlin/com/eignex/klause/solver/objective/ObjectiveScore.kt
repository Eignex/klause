package com.eignex.klause.solver.objective

import com.eignex.util.numbers.BigFraction

// The canonical score of a feasible point, ordered with the lower one first. Two exact scores compare exactly; the
// binary64 value stands in for a score known only by it, and reports an exact one. A NaN value orders with nothing, so
// no score is below it and it is below none.
internal class ObjectiveScore private constructor(val value: Double, val exact: BigFraction?) :
    Comparable<ObjectiveScore> {

    // Least double no lower than this score, infinite when it lies above every finite one: the cutoff a consumer of
    // doubles may prune against without losing a point below the score.
    val upperValue: Double get() = exact?.ceilingDouble()?.coerceAtLeast(-Double.MAX_VALUE) ?: value

    // Greatest double no higher than this score, which stays a proved bound wherever the score is one.
    val lowerValue: Double get() = exact?.floorDouble()?.coerceAtMost(Double.MAX_VALUE) ?: value

    override fun compareTo(other: ObjectiveScore): Int {
        val left = exact
        val right = other.exact
        return when {
            left != null && right != null -> left.compareTo(right)
            value < other.value -> -1
            value > other.value -> 1
            else -> 0
        }
    }

    companion object {
        // Above every score, for a search without an incumbent.
        val NONE = ObjectiveScore(Double.POSITIVE_INFINITY, null)

        fun binary64(value: Double): ObjectiveScore = ObjectiveScore(value, null)

        fun exact(value: BigFraction): ObjectiveScore = ObjectiveScore(value.nearestFiniteDouble(), value)
    }
}

// The double that reports an exact score. One past the finite range saturates, so it stays a reportable value.
internal fun BigFraction.nearestFiniteDouble(): Double = toDouble().coerceIn(-Double.MAX_VALUE, Double.MAX_VALUE)
