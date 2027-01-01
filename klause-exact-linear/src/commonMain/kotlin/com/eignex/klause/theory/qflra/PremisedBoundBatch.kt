package com.eignex.klause.theory.qflra

import com.eignex.klause.lp.bounding.LpPremisedBound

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
