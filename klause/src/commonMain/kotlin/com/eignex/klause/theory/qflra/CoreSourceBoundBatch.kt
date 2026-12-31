package com.eignex.klause.theory.qflra

import com.eignex.klause.lp.bounding.LpPremisedBound
import com.eignex.klause.lp.bounding.LpPropagator
import com.eignex.klause.lp.engine.ExactLpBounds
import com.eignex.klause.lp.engine.ExactLpSide
import com.eignex.klause.lp.engine.LpBoundBatchResult
import com.eignex.klause.lp.engine.strongerThan
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.MutableIntObjectMap

internal class PremisedBoundBatch {
    val bounds = ArrayList<LpPremisedBound>()
    private var leastColumn = Int.MAX_VALUE

    fun hasBoundsBelow(columns: Int): Boolean = leastColumn < columns

    fun add(bound: LpPremisedBound) {
        bounds += bound
        leastColumn = minOf(leastColumn, bound.column)
    }

    fun clear() {
        bounds.clear()
        leastColumn = Int.MAX_VALUE
    }
}

internal class CoreSourceBoundBatch(
    private val lp: LpPropagator,
    private val defineRows: () -> Boolean,
    private val committed: (Int, Boolean) -> Unit,
) {
    private val pending = PremisedBoundBatch()
    private val completedComparisons = IntArrayList()
    private val completedBoundEnds = IntArrayList()
    private val completedStrict = IntArrayList()
    private val lower = MutableIntObjectMap<ExactLpSide>(initialCapacity = 2)
    private val upper = MutableIntObjectMap<ExactLpSide>(initialCapacity = 2)
    var conflict = false
        private set

    fun hasBoundsBelow(columns: Int): Boolean = pending.hasBoundsBelow(columns)

    private fun activeSide(column: Int, upperSide: Boolean): ExactLpSide? =
        (if (upperSide) upper[column] else lower[column])
            ?: if (hasColumn(column)) lp.state?.activeSide(column, upperSide)?.side else null

    private fun hasColumn(column: Int): Boolean = lp.state.let { it != null && column < it.model.numVars }

    fun add(bound: LpPremisedBound): Boolean {
        val column = bound.column
        val previous = activeSide(column, bound.upper)
        if (previous != null && !bound.side.strongerThan(previous, bound.upper)) return true
        pending.add(bound)
        val sides = if (bound.upper) upper else lower
        sides.put(column, bound.side)
        return ExactLpBounds(activeSide(column, false), activeSide(column, true)).consistent
    }

    fun complete(index: Int, strict: Boolean) {
        completedComparisons.add(index)
        completedBoundEnds.add(pending.bounds.size)
        completedStrict.add(if (strict) 1 else 0)
    }

    fun flush(): Boolean {
        // Refused definitions leave the bounds that come before the first of them in force.
        val defined = defineRows()
        val bounds = if (defined) pending.bounds else pending.bounds.takeWhile { hasColumn(it.column) }
        val result = lp.assertBounds(bounds)
        if (result is LpBoundBatchResult.Declined) return false
        // Counts address strengthened sides, including both sides of an equality, rather than source rows.
        for (index in 0 until completedComparisons.size) {
            if (completedBoundEnds[index] > result.count) break
            committed(completedComparisons[index], completedStrict[index] != 0)
        }
        pending.clear()
        completedComparisons.clear()
        completedBoundEnds.clear()
        completedStrict.clear()
        lower.clear()
        upper.clear()
        conflict = result is LpBoundBatchResult.Conflict
        return defined && !conflict
    }
}
