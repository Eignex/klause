package com.eignex.klause.factor.table.internals

import com.eignex.klause.ir.IntDomain
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.MutableIntIntMap

// Domain refs and per-cell array positions for the variable-array Element unchanged/dead-cell fast path.
internal class ElementCache(cells: LongArray) {
    var indexDomain: IntDomain? = null
    var resultDomain: IntDomain? = null
    val cellDomains = arrayOfNulls<IntDomain>(cells.size)
    private val first = MutableIntIntMap(cells.size)
    val cellNextPos = IntArray(cells.size)
    val excludeBuf = IntArrayList()

    init {
        for (pos in cells.indices.reversed()) {
            val variable = cells[pos].toInt()
            cellNextPos[pos] = first.getOrDefault(variable, -1)
            first.put(variable, pos)
        }
    }

    fun firstPosition(variable: Int): Int = first.getOrDefault(variable, -1)
}
